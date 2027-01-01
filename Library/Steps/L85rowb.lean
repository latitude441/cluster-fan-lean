/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L85flag
public import Library.Steps.L85cyc
public import Library.Steps.L73winx
public import Library.StepsL3s.L3split
public import Library.Steps.L73foldx
public import Library.Steps.L85cor2
public import Library.Steps.Classnc
public import Library.StepsL1l.M102
public import Library.StepsL1l.M095

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.ambiguousOpen false

namespace L85RowB

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- `E_7` at `j ≡ 5 (mod 10)`, `H_4` at `j ≡ 8 (mod 16)`, `E_8` at `j ≡ 4, 8, 12 (mod 16)`. No exponent is left out for the other types. -/
def LeftOut (T : UCore.TypeName) (j : ℕ) : Prop := match T with
  | .E7 => j % 10 = 5
  | .H4 => j % 16 = 8
  | .E8 => j % 4 = 0 ∧ j % 16 ≠ 0
  | _ => False

/-- For every
`j ≥ 0` that is not left out and every `u` in its group, the orbit complex `Rot(j, u)` of `R^j ∘ u` on `CPF(Q)` is pure and shellable, and Cohen-Macaulay over `ℤ`. -/
def BYTYPE : Prop :=
  ∀ (Q : CoxFactor) (T : UCore.TypeName) (e : Q.B ≃ Fin T.rank), T.Valid → UCore.HasEntries T (CoxeterMatrix.reindex e Q.M) →
    ∀ (j : ℕ) (u : Q.G), ¬ LeftOut T j → SHL.Shellable (L85Cyc.Rot Q j u) ∧ IsCM (L85Cyc.Rot Q j u)

/-- every finite irreducible coloured Coxeter system has a type -/
def HASTYPE : Prop := ∀ Q : CoxFactor, ∃ (T : UCore.TypeName) (e : Q.B ≃ Fin T.rank), T.Valid ∧ UCore.HasEntries T (CoxeterMatrix.reindex e Q.M)

/-- the datum is a cut (over the base or not) that does not hold the last tile `t`. (The number `t` stands for a residual part of weight `a t`.) -/
def CutNoLast {t e : ℕ} : L85Punct.Arc (Fin (t + 1) × ZMod e) → Prop
  | .cut _ _ C => ∀ s ∈ C, s.1 ≠ Fin.last t
  | .over _ _ C => ∀ s ∈ C, s.1 ≠ Fin.last t
  | .ray _ _ => False

/-- it is pure and shellable, Cohen-Macaulay over `ℤ`, and of dimension `t - 1`. -/
def INTERVAL : Prop :=
  ∀ (t : ℕ) (a : Fin (t + 1) → ℕ) (e : ℕ), (∀ i, 1 ≤ a i) → 2 ≤ e →
    (∃ K : Finset (Finset (L85Punct.Arc (Fin (t + 1) × ZMod e))),
      ∀ s, s ∈ K ↔ (∀ c ∈ s, L85Flag.Valid a e Finset.univ c ∧ CutNoLast c) ∧ ∀ c ∈ s, ∀ c' ∈ s, L85Flag.Fit a e c c') ∧
    ∀ [LinearOrder (L85Punct.Arc (Fin (t + 1) × ZMod e))] (K : Finset (Finset (L85Punct.Arc (Fin (t + 1) × ZMod e)))),
      (∀ s, s ∈ K ↔ (∀ c ∈ s, L85Flag.Valid a e Finset.univ c ∧ CutNoLast c) ∧ ∀ c ∈ s, ∀ c' ∈ s, L85Flag.Fit a e c c') →
        SHL.Shellable K ∧ IsCM K ∧ dim K = (t : ℤ) - 1

def UNIT_L85ROWB : Prop := BYTYPE ∧ HASTYPE ∧ INTERVAL

end L85RowB

/-! ### The weighted interval complex as a part of the punctured polygon complex -/

namespace L85Row

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu

section star
variable {S : Type} [DecidableEq S] {I : Type} {w κ : S → ℕ} {idx : S → I} {sh : S → S} {pref : S → Prop} {h : Arc S → Prop} {l : I}

/-- a cut (over the base or not) without the tile `l` -/
def OkA (idx : S → I) (l : I) : Arc S → Prop
  | .cut _ _ C => ∀ s ∈ C, idx s ≠ l
  | .over _ _ C => ∀ s ∈ C, idx s ≠ l
  | .ray _ _ => False

theorem goodF_mono {h h' : ℕ × ℕ × Finset S → Prop} (hh : ∀ c, h c → h' c) (k : F S) : ∀ (L : Prop) (q o : ℕ), good h κ L q o k → good h' κ L q o k := by
  induction k with
  | nil => intro _ _ _ _; trivial
  | leaf r ih => intro L q o hg; exact ih _ _ _ hg
  | node y j r ihj ihr => intro L q o ⟨h1, h2, h3⟩; exact ⟨h1.imp (hh _) id, ihj _ _ _ h2, ihr _ _ _ h3⟩

theorem goodP_mono {h h' : Arc S → Prop} (hh : ∀ c, h c → h' c) (p : Pn S) : ∀ (o : ℕ) (K : Finset S), goodP sh κ pref h o K p → goodP sh κ pref h' o K p := by
  induction p with
  | up x A r B ih =>
    intro o K ⟨h1, h2, h3, h4⟩
    exact ⟨goodF_mono (fun _ => hh _) _ _ _ _ h1, goodF_mono (fun _ => hh _) _ _ _ _ h2, h3.imp (hh _) id, ih _ _ h4⟩
  | two x A f B =>
    intro o K ⟨h1, h2, h3, h4⟩
    exact ⟨goodF_mono (fun _ => hh _) _ _ _ _ h1, goodF_mono (fun _ => hh _) _ _ _ _ h2, goodF_mono (fun _ => hh _) _ _ _ _ h3, h4.imp (hh _) id⟩

/-- without rays and without cuts over the base in `h`, the base tile has a preferred phase -/
theorem root_pref (hdown : ∀ s s', pref s → κ s' < κ s → pref s') (p : Pn S) : ∀ (o : ℕ) (K : Finset S), goodP sh κ pref h o K p →
    (∀ g C, ¬ h (.ray g C)) → (∀ lo hi C, K ⊆ C → ¬ h (.over lo hi C)) → pref (root p) := by
  induction p with
  | up x A r B ih =>
    intro o K ⟨_, _, h3, h4⟩ hr ho
    obtain ⟨_, h5⟩ := h3.resolve_left (ho _ _ _ (fun s hs => by simp [hs]))
    exact hdown _ _ (ih _ _ h4 hr (fun lo hi C hC => ho lo hi C (fun s hs => hC (by simp [hs])))) h5
  | two x A f B =>
    intro o K ⟨_, _, _, h4⟩ hr _
    exact (h4.resolve_left (hr _ _)).2.2

theorem star (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) (hdown : ∀ s s', pref s → κ s' < κ s → pref s')
    (hlast : ∀ s s', idx s = l → pref s' → κ s' ≤ κ s) (hh : ∀ c, h c → OkA idx l c) (p : Pn S) :
    ∀ (o : ℕ) (K : Finset S), VP w p → goodP sh κ pref h o K p → (∃ s ∈ tlP p, idx s = l) → (∀ s ∈ K, idx s ≠ l) →
      ((tlP p).map idx).Nodup → ∃ g C, Arc.ray g C ∈ DP sh o K p ∧ ∀ c ∈ DP sh o K p, c ≠ Arc.ray g C → OkA idx l c := by
  have hr : ∀ g C, ¬ h (.ray g C) := fun g C hc => hh _ hc
  have hA : ∀ {A : F S} {o : ℕ}, good (fun c => h (cA c)) κ False 0 o A → ∀ s ∈ tl A, idx s ≠ l := by
    intro A o hg s hs
    rcases min_prop hg hs with ⟨c, _, hc, hs'⟩ | hf
    · exact hh _ hc s hs'
    · exact hf.1.elim
  have hAd : ∀ {A : F S} {o : ℕ}, V w A → (∀ s ∈ tl A, idx s ≠ l) → ∀ a ∈ ar o A, OkA idx l (cA a) := by
    intro A o hv hs a ha s hsa
    exact hs s (mem_con.1 ((ar_bd hw hv ha).2.2.2.1 hsa))
  have hBd : ∀ {A : F S} {o : ℕ}, V w A → (∀ s ∈ tl A, idx s ≠ l) → ∀ a ∈ ar o A, OkA idx l (cB sh a) := by
    intro A o hv hs a ha s hsa
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hsa
    rw [hidx]; exact hs s' (mem_con.1 ((ar_bd hw hv ha).2.2.2.1 hs'))
  induction p with
  | up x A r B ih =>
    intro o K hv ⟨g1, g2, g3, g4⟩ ⟨s0, hs0, hl0⟩ hK hn
    obtain ⟨l1, vA, vB, vr⟩ := hv
    have h1 := hA g1
    have hx : idx x ≠ l := by
      intro hx
      have g5 := (g3.resolve_left (fun hc => hh _ hc x (by simp) hx)).2
      have := hlast x (root r) hx (root_pref hdown r _ _ g4 hr (fun lo hi C hC hc => hh _ hc x (hC (by simp)) hx))
      omega
    have h2 : ∀ s ∈ tl B, idx s ≠ l := by
      intro s hs hsl
      rcases min_prop g2 hs with ⟨c, _, hc, hs'⟩ | hf
      · exact hh _ hc (sh s) (Finset.mem_image_of_mem _ hs') (by rw [hidx, hsl])
      · rcases g3 with g3 | ⟨rfl, _⟩
        · exact hh _ g3 s (by simp [mem_con, hs]) hsl
        · simp [tl] at hs
    have hK' : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), idx s ≠ l := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_union, mem_con] at hs
      rcases hs with rfl | hs | hs | hs
      exacts [hx, hK s hs, h1 s hs, h2 s hs]
    have hs0' : s0 ∈ tlP r := by
      simp only [tlP, List.mem_cons, List.mem_append] at hs0
      rcases hs0 with rfl | hs | hs | hs
      exacts [absurd hl0 hx, absurd hl0 (h1 _ hs), absurd hl0 (h2 _ hs), hs]
    obtain ⟨g, C, h5, h6⟩ := ih _ _ vr g4 ⟨s0, hs0', hl0⟩ hK' (nd_up hn)
    refine ⟨g, C, mem_up.2 (.inr (.inr (.inr h5))), fun c hc hne => ?_⟩
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    exacts [hAd vA h1 a ha, hBd vB h2 a ha, hK', h6 c hc hne]
  | two x A f B =>
    intro o K hv ⟨g1, g2, g3, g4⟩ ⟨s0, hs0, hl0⟩ hK hn
    obtain ⟨l1, lf, vA, vf, vB⟩ := hv
    have h1 := hA g1
    obtain ⟨rfl, rfl, _⟩ := g4.resolve_left (hr _ _)
    refine ⟨_, _, mem_two.2 (.inr (.inr (.inl rfl))), fun c hc hne => ?_⟩
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · exact hAd vA h1 a ha
    · simp [ar] at ha
    · exact absurd rfl hne
    · simp [ar] at ha

end star
end L85Row

namespace L85Row

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu L85Flag F1 SHL

/-- a cut without the last tile (`t` packets with the numbers `0, ..., t - 1`; the number `t` stands for the residual part of weight `a t ≥ 1`) -/
def Ok (t e : ℕ) : Arc (Fin (t + 1) × ZMod e) → Prop := OkA Prod.fst (Fin.last t)

/-- the faces of the weighted interval complex -/
def InY {t : ℕ} (a : Fin (t + 1) → ℕ) (e : ℕ) (s : Finset (Arc (Fin (t + 1) × ZMod e))) : Prop :=
  (∀ c ∈ s, Valid a e Finset.univ c ∧ Ok t e c) ∧ ∀ c ∈ s, ∀ c' ∈ s, Fit a e c c'

theorem inY_iff {t : ℕ} {a : Fin (t + 1) → ℕ} {e : ℕ} (ha : ∀ i, 1 ≤ a i) (he : 2 ≤ e) (s : Finset (Arc (Fin (t + 1) × ZMod e))) :
    InY a e s ↔ ∃ p, IsTiling a e p ∧ s ⊆ data e p ∧ ∀ c ∈ s, Ok t e c := by
  have hf := HXL85FLAG.flag (t + 1) a e (by omega) ha he s
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, hs⟩ := hf.2 ⟨fun c hc => (h1 c hc).1, h2⟩
    exact ⟨p, hp, hs, fun c hc => (h1 c hc).2⟩
  · rintro ⟨p, hp, hs, h3⟩
    obtain ⟨h1, h2⟩ := hf.1 ⟨p, hp, hs⟩
    exact ⟨fun c hc => ⟨h1 c hc, h3 c hc⟩, h2⟩

theorem interval {t : ℕ} (a : Fin (t + 1) → ℕ) (e : ℕ) (ha : ∀ i, 1 ≤ a i) (he : 2 ≤ e) :
    (∃ K : Finset (Finset (Arc (Fin (t + 1) × ZMod e))), ∀ s, s ∈ K ↔ InY a e s) ∧
    ∀ [LinearOrder (Arc (Fin (t + 1) × ZMod e))] (K : Finset (Finset (Arc (Fin (t + 1) × ZMod e)))),
      (∀ s, s ∈ K ↔ InY a e s) → Shellable K ∧ IsCM K ∧ dim K = (t : ℤ) - 1 := by
  classical
  have : NeZero e := ⟨by omega⟩
  have : Fact (1 < e) := ⟨by omega⟩
  let S := Fin (t + 1) × ZMod e
  let w : S → ℕ := fun s => a s.1
  let κ : S → ℕ := fun s => s.1.1 + (t + 1) * s.2.val
  let pref : S → Prop := fun s => s.2 = 0
  have hw : ∀ s, 1 ≤ w s := fun s => ha _
  have hidx : ∀ s : S, Prod.fst (turn e s) = Prod.fst s := fun s => rfl
  have hwi : ∀ s s' : S, Prod.fst s = Prod.fst s' → w s = w s' := fun s s' h => by simp only [w, h]
  have hκ : Function.Injective κ := by
    intro s s' h
    simp only [κ] at h
    have h1 := s.1.2; have h2 := s'.1.2
    have m1 : (s.1.1 + (t + 1) * s.2.val) % (t + 1) = s.1.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have m2 : (s'.1.1 + (t + 1) * s'.2.val) % (t + 1) = s'.1.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have e1 : s.1.1 = s'.1.1 := by rw [← m1, ← m2, h]
    have e2 : s.2.val = s'.2.val := by
      have : (t + 1) * s.2.val = (t + 1) * s'.2.val := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Prod.ext (Fin.ext e1) (ZMod.val_injective e e2)
  have hsh : ∀ s : S, turn e s ≠ s := by
    intro s h
    have := congrArg Prod.snd h
    simp only [turn, add_eq_left] at this
    exact one_ne_zero this
  have hinj : Function.Injective (turn (t := t + 1) e) := by
    intro s s' h
    simp only [turn, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  have hpu : ∀ s s' : S, Prod.fst s = Prod.fst s' → pref s → pref s' → s = s' := fun s s' h1 h2 h3 => Prod.ext h1 (h2.trans h3.symm)
  have hval : ∀ s : S, ¬ pref s → t + 1 ≤ (t + 1) * s.2.val := by
    intro s h1
    have h5 : 1 ≤ s.2.val := Nat.one_le_iff_ne_zero.2 (fun h6 => h1 ((ZMod.val_eq_zero _).1 h6))
    have := Nat.mul_le_mul_left (t + 1) h5
    omega
  have hdown : ∀ s s' : S, pref s → κ s' < κ s → pref s' := by
    intro s s' h1 h2
    by_contra h4
    have := hval s' h4
    simp only [pref] at h1
    simp only [κ, h1, ZMod.val_zero, mul_zero, add_zero] at h2
    have h3 := s.1.2
    omega
  have hpref : ∀ s : S, ¬ pref s → ∃ s0 : S, Prod.fst s0 = Prod.fst s ∧ κ s0 < κ s := by
    intro s h1
    refine ⟨(s.1, 0), rfl, ?_⟩
    have := hval s h1
    simp only [κ, ZMod.val_zero, mul_zero, add_zero]
    omega
  have hlast : ∀ s s' : S, Prod.fst s = Fin.last t → pref s' → κ s' ≤ κ s := by
    intro s s' h1 h2
    simp only [pref] at h2
    have h3 := s'.1.2
    simp only [κ, h2, ZMod.val_zero, mul_zero, add_zero, h1, Fin.val_last]
    omega
  have nd : ∀ p, IsTiling a e p → ((tlP p).map Prod.fst).Nodup := fun p hp => hp.2.nodup_iff.2 (List.nodup_finRange _)
  have dj : ∀ p : Pn S, DJ Prod.fst (∅ : Finset S) (tlP p) := fun p s hs => absurd hs (Finset.notMem_empty _)
  have ki : ∀ s ∈ (∅ : Finset S), ∀ u ∈ (∅ : Finset S), Prod.fst s = Prod.fst u → s = u := fun s hs => absurd hs (Finset.notMem_empty _)
  have hcard : ∀ p, IsTiling a e p → (data e p).card = t + 1 := by
    intro p hp
    rw [data, card_DP hw hidx hsh hinj p 0 ∅ hp.1 (nd p hp) (dj p) ki]
    have := hp.2.length_eq
    simpa using this
  have pq : ∀ p p', IsTiling a e p → IsTiling a e p' → ((tlP p).map Prod.fst).Perm ((tlP p').map Prod.fst) := fun p p' h1 h2 => h1.2.trans h2.2.symm
  have uq : ∀ (h : Arc S → Prop) p p', IsTiling a e p → IsTiling a e p' → goodP (turn e) κ pref h 0 ∅ p → goodP (turn e) κ pref h 0 ∅ p' →
      (∀ c, h c → c ∈ data e p ∧ c ∈ data e p') → p = p' := by
    intro h p p' h1 h2 g1 g2 hag
    exact uniqP hw hκ hidx hwi hdown hsh hinj hpu p p' 0 ∅ h1.1 h2.1 (nd p h1) (nd p' h2) (dj p) (dj p') ki (pq p p' h1 h2) g1 g2
      (fun c hc => ⟨fun _ => (hag c hc).2, fun _ => (hag c hc).1⟩)
  obtain ⟨x0, l0, hl0⟩ : ∃ x0 l0, (List.finRange (t + 1)).map (fun i => (i, (0 : ZMod e))) = x0 :: l0 := by
    cases hc : (List.finRange (t + 1)).map (fun i => (i, (0 : ZMod e))) with
    | nil => have := congrArg List.length hc; simp at this
    | cons x l => exact ⟨x, l, rfl⟩
  have hchain := chain_ok (w := w) hw l0 x0
  have hex : IsTiling a e (chain w x0 l0) := by
    refine ⟨hchain.1, ?_⟩
    rw [hchain.2, ← hl0, List.map_map]
    simp [Function.comp_def]
  have hlv : ∀ p, IsTiling a e p → lvP p = lvP (chain w x0 l0) := fun p hp => lvP_congr hw hwi hp.1 hex.1 (pq _ _ hp hex)
  let N := lvP (chain w x0 l0)
  have hsub : ∀ p, IsTiling a e p → data e p ⊆ allArcs N := by
    intro p hp c hc
    exact mem_all (le_of_eq (hlv p hp)) (pos_DP hw p 0 ∅ hp.1 c hc)
  let Q : Finset (Arc S) → Pn S → Prop := fun s p => goodP (turn e) κ pref (fun c => c ∈ s) 0 ∅ p
  let fl : Pn S → Finset (Arc S) := fun p => (data e p).filter (Ok t e)
  have mfl : ∀ p c, c ∈ fl p ↔ c ∈ data e p ∧ Ok t e c := fun p c => Finset.mem_filter
  -- descent to a tiling without improving move
  have desc : ∀ (H : Finset (Arc S)) p, IsTiling a e p → H ⊆ data e p → ∃ q, IsTiling a e q ∧ H ⊆ data e q ∧ Q H q ∧ rkP w κ q ≤ rkP w κ p := by
    intro H p hp hH
    let P : Finset (Finset (Arc S)) := (allArcs N).powerset.filter fun s => ∃ q, IsTiling a e q ∧ data e q = s ∧ H ⊆ s
    have dinj : ∀ p p', IsTiling a e p → IsTiling a e p' → data e p = data e p' → p = p' := by
      intro p p' h1 h2 hd
      refine uq (fun c => c ∈ data e p) p p' h1 h2 (goodP_all p 0 ∅ (fun c hc => hc)) (goodP_all p' 0 ∅ (fun c hc => ?_)) (fun c hc => ⟨hc, hd ▸ hc⟩)
      show c ∈ data e p
      rw [hd]; exact hc
    let key : Finset (Arc S) → List ℕ := fun s => if hs : ∃ p, IsTiling a e p ∧ data e p = s then rkP w κ hs.choose else []
    have hkey : ∀ p, IsTiling a e p → key (data e p) = rkP w κ p := by
      intro p hp
      have hs : ∃ p', IsTiling a e p' ∧ data e p' = data e p := ⟨p, hp, rfl⟩
      simp only [key]
      rw [dite_eq_left hs, dinj _ _ hs.choose_spec.1 hp hs.choose_spec.2]
    have mP : ∀ q, IsTiling a e q → H ⊆ data e q → data e q ∈ P := fun q hq hs =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hsub q hq), q, hq, rfl, hs⟩
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image P key ⟨_, mP p hp hH⟩
    obtain ⟨-, q, hq, rfl, hHq⟩ := Finset.mem_filter.1 hs
    refine ⟨q, hq, hHq, ?_, ?_⟩
    · by_contra hb
      obtain ⟨q', h1, h2, ⟨d, h3, h4, h5⟩, h6⟩ := improveP (idx := Prod.fst) hw hκ hidx hwi hpref q 0 ∅ hq.1 (nd q hq) (dj q) hb
      have hq' : IsTiling a e q' := ⟨h1, h2.trans hq.2⟩
      have h7 := hmin _ (mP q' hq' (fun c hc => h5 c (hHq hc) (fun hcd => h4 (hcd ▸ hc))))
      rw [hkey q hq, hkey q' hq'] at h7
      exact absurd h6.lt (not_lt.2 h7)
    · have h7 := hmin _ (mP p hp hH)
      rwa [hkey q hq, hkey p hp] at h7
  -- the first tiling over a face of cuts without the last tile
  have st : ∀ (H : Finset (Arc S)) p, IsTiling a e p → Q H p → (∀ c ∈ H, Ok t e c) → (fl p).card = t := by
    intro H p hp hg hO
    have hin : ∃ s ∈ tlP p, Prod.fst s = Fin.last t := by
      have : Fin.last t ∈ (tlP p).map Prod.fst := hp.2.mem_iff.2 (List.mem_finRange _)
      simpa using this
    obtain ⟨g, C, h1, h2⟩ := star (l := Fin.last t) hw hidx hdown hlast hO p 0 ∅ hp.1 hg hin (fun s hs => absurd hs (Finset.notMem_empty _)) (nd p hp)
    have : fl p = (data e p).erase (Arc.ray g C) := by
      ext c; rw [mfl, Finset.mem_erase]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨fun h5 => by rw [h5] at h4; exact h4, h3⟩
      · rintro ⟨h3, h4⟩; exact ⟨h4, h2 c h4 h3⟩
    have h1' : Arc.ray g C ∈ data e p := h1
    rw [this, Finset.card_erase_of_mem h1', hcard p hp]; rfl
  let Φ : Finset (Finset (Arc S)) := (allArcs N).powerset.filter fun s => ∃ p, IsTiling a e p ∧ fl p = s ∧ Q s p
  have mΦ : ∀ s, s ∈ Φ ↔ ∃ p, IsTiling a e p ∧ fl p = s ∧ Q s p := by
    intro s
    simp only [Φ, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨p, hp, rfl, _⟩ := h; exact (Finset.filter_subset _ _).trans (hsub p hp), h⟩⟩
  have flO : ∀ p, ∀ c ∈ fl p, Ok t e c := fun p c hc => ((mfl p c).1 hc).2
  have up1 : ∀ (H : Finset (Arc S)) p, IsTiling a e p → H ⊆ data e p → (∀ c ∈ H, Ok t e c) →
      ∃ q, IsTiling a e q ∧ H ⊆ fl q ∧ Q (fl q) q ∧ rkP w κ q ≤ rkP w κ p := by
    intro H p hp hH hO
    obtain ⟨q, h1, h2, h3, h4⟩ := desc H p hp hH
    have h5 : H ⊆ fl q := fun c hc => (mfl q c).2 ⟨h2 hc, hO c hc⟩
    exact ⟨q, h1, h5, goodP_mono (fun c hc => h5 hc) q 0 ∅ h3, h4⟩
  have fuq : ∀ p q, IsTiling a e p → IsTiling a e q → Q (fl p) p → Q (fl q) q → fl p = fl q → p = q := by
    intro p q hp hq g1 g2 he
    refine uq (fun c => c ∈ fl p) p q hp hq g1 (by rw [he]; exact g2) fun c hc => ⟨((mfl p c).1 hc).1, ?_⟩
    rw [he] at hc; exact ((mfl q c).1 hc).1
  constructor
  · refine ⟨(allArcs N).powerset.filter (fun s => InY a e s), fun s => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨p, hp, hs, _⟩ := (inY_iff ha he s).1 h; exact hs.trans (hsub p hp), h⟩⟩
  · intro _ K hK
    let key : Finset (Arc S) → List ℕ := fun s => if hs : ∃ p, IsTiling a e p ∧ fl p = s ∧ Q s p then rkP w κ hs.choose else []
    have hkey : ∀ p, IsTiling a e p → Q (fl p) p → key (fl p) = rkP w κ p := by
      intro p hp hg
      have hs : ∃ p', IsTiling a e p' ∧ fl p' = fl p ∧ Q (fl p) p' := ⟨p, hp, rfl, hg⟩
      simp only [key]
      rw [dite_eq_left hs, fuq _ _ hs.choose_spec.1 hp (by rw [hs.choose_spec.2.1]; exact hs.choose_spec.2.2) hg hs.choose_spec.2.1]
    have imp : ∀ (H : Finset (Arc S)) p, IsTiling a e p → Q (fl p) p → H ⊆ fl p → ¬ Q H p →
        ∃ f' ∈ Φ, H ⊆ f' ∧ key f' < key (fl p) ∧ ∃ x ∈ fl p, ∀ c ∈ fl p, c ≠ x → c ∈ f' := by
      intro H p hp hg hH hb
      obtain ⟨p', h1, h2, ⟨d, h3, h4, h5⟩, h6⟩ := improveP (idx := Prod.fst) hw hκ hidx hwi hpref p 0 ∅ hp.1 (nd p hp) (dj p) hb
      have hp' : IsTiling a e p' := ⟨h1, h2.trans hp.2⟩
      obtain ⟨q, q1, q2, q3, q4⟩ := up1 ((fl p).erase d) p' hp'
        (fun c hc => h5 c ((mfl p c).1 (Finset.mem_of_mem_erase hc)).1 (Finset.ne_of_mem_erase hc)) (fun c hc => flO p c (Finset.mem_of_mem_erase hc))
      have hlt : rkP w κ q < rkP w κ p := lt_of_le_of_lt q4 h6.lt
      have hd : d ∈ fl p := by
        by_contra hd
        rw [Finset.erase_eq_of_notMem hd] at q2
        have h7 : fl p = fl q := Finset.eq_of_subset_of_card_le q2 (by rw [st _ p hp hg (flO p), st _ q q1 q3 (flO q)])
        rw [fuq p q hp q1 hg q3 h7] at hlt
        exact lt_irrefl _ hlt
      refine ⟨fl q, (mΦ _).2 ⟨q, q1, rfl, q3⟩, fun c hc => q2 (Finset.mem_erase.2 ⟨fun hcd => h4 (hcd ▸ hc), hH hc⟩), ?_, d, hd, fun c hc hcd => q2 (Finset.mem_erase.2 ⟨hcd, hc⟩)⟩
      rw [hkey p hp hg, hkey q q1 q3]; exact hlt
    have hne : Φ.Nonempty := by
      obtain ⟨q, q1, _, q3, _⟩ := up1 ∅ _ hex (Finset.empty_subset _) (fun c hc => absurd hc (Finset.notMem_empty _))
      exact ⟨_, (mΦ _).2 ⟨q, q1, rfl, q3⟩⟩
    have hS := crit K Φ hne (fun s => by
        rw [hK, inY_iff ha he]; constructor
        · rintro ⟨p, hp, hs, hO⟩
          obtain ⟨q, q1, q2, q3, _⟩ := up1 s p hp hs hO
          exact ⟨_, (mΦ _).2 ⟨q, q1, rfl, q3⟩, q2⟩
        · rintro ⟨f, hf, hs⟩; obtain ⟨p, hp, rfl, _⟩ := (mΦ _).1 hf
          exact ⟨p, hp, fun c hc => ((mfl p c).1 (hs hc)).1, fun c hc => ((mfl p c).1 (hs hc)).2⟩) t
      (fun f hf => by obtain ⟨p, hp, rfl, hg⟩ := (mΦ _).1 hf; exact st _ p hp hg (flO p)) key (by
        intro H f hf g hg h1 h2 hne
        obtain ⟨p, hp, rfl, gp⟩ := (mΦ _).1 hf
        obtain ⟨p', hp', rfl, gp'⟩ := (mΦ _).1 hg
        by_cases g1 : Q H p
        · by_cases g2 : Q H p'
          · exact absurd (congrArg fl (uq _ p p' hp hp' g1 g2 (fun c hc => ⟨((mfl p c).1 (h1 hc)).1, ((mfl p' c).1 (h2 hc)).1⟩))) hne
          · exact .inr (imp H p' hp' gp' h2 g2)
        · exact .inl (imp H p hp gp h1 g1))
    exact ⟨hS.1, SHCM.unitProof_SHCM.{0, 0}.2.1 _ K hS.1, hS.2⟩

end L85Row

/-! ### Rows of a polygon model: classes of tokens and sides -/

namespace L85Row

open L85Punct L85Flag HXL85FLAG

section Group
variable {Tok : Type} [Fintype Tok] [DecidableEq Tok]

/-- the element `u^s ν^b` -/
def GA (u ν : Equiv.Perm Tok) (s b : ℤ) : Equiv.Perm Tok := u ^ s * ν ^ b

variable {u ν : Equiv.Perm Tok}

theorem GA_add (h : Commute u ν) (s b s' b' : ℤ) : GA u ν (s + s') (b + b') = GA u ν s b * GA u ν s' b' := by
  unfold GA
  rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (u ^ s') (ν ^ b), ((h.zpow_right b).zpow_left s').eq, mul_assoc]

theorem GA_zero : GA u ν 0 0 = 1 := by simp [GA]

theorem GA_neg (h : Commute u ν) (s b : ℤ) : GA u ν (-s) (-b) = (GA u ν s b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← GA_add h, neg_add_cancel, neg_add_cancel, GA_zero]

/-- all tokens with a class in `C` -/
def pre {t e : ℕ} (cl : Tok → Fin (t + 1) × ZMod e) (C : Finset (Fin (t + 1) × ZMod e)) : Finset Tok := Finset.univ.filter fun l => cl l ∈ C

theorem mem_pre {t e : ℕ} {cl : Tok → Fin (t + 1) × ZMod e} {C : Finset (Fin (t + 1) × ZMod e)} {l : Tok} : l ∈ pre cl C ↔ cl l ∈ C := by simp [pre]

/-- all phases raised by `k` -/
def addp {t e : ℕ} (C : Finset (Fin t × ZMod e)) (k : ZMod e) : Finset (Fin t × ZMod e) := C.image fun s => (s.1, s.2 + k)

theorem mem_addp {t e : ℕ} {C : Finset (Fin t × ZMod e)} {k : ZMod e} {s : Fin t × ZMod e} : s ∈ addp C k ↔ (s.1, s.2 - k) ∈ C := by
  unfold addp
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s', h, rfl⟩; simpa using h
  · intro h; exact ⟨_, h, by simp⟩

theorem addp_add {t e : ℕ} (C : Finset (Fin t × ZMod e)) (k k' : ZMod e) : addp (addp C k) k' = addp C (k + k') := by
  ext s; rw [mem_addp, mem_addp, mem_addp]; simp only; rw [sub_sub, add_comm k' k]

theorem addp_zero {t e : ℕ} (C : Finset (Fin t × ZMod e)) : addp C 0 = C := by ext s; rw [mem_addp]; simp

theorem addp_bk {t e : ℕ} (C : Finset (Fin t × ZMod e)) : C.image (bk e) = addp C (-1) := by
  unfold addp bk; congr 1; funext s; rw [sub_eq_add_neg]

theorem addp_mono {t e : ℕ} {C C' : Finset (Fin t × ZMod e)} (h : C ⊆ C') (k : ZMod e) : addp C k ⊆ addp C' k := Finset.image_subset_image h

theorem addp_flip {t e : ℕ} {C C' : Finset (Fin t × ZMod e)} {k : ZMod e} (h : addp C k ⊆ C') : C ⊆ addp C' (-k) := by
  have := addp_mono h (-k)
  rwa [addp_add, add_neg_cancel, addp_zero] at this

theorem once_addp {t e : ℕ} {C : Finset (Fin t × ZMod e)} (h : Once e C) (k : ZMod e) : Once e (addp C k) := once_image (fun _ => rfl) h
theorem wt_addp {t e : ℕ} {a : Fin t → ℕ} {C : Finset (Fin t × ZMod e)} (h : Once e C) (k : ZMod e) : wt a e (addp C k) = wt a e C := wt_image (fun _ => rfl) h
theorem ix_addp {t e : ℕ} {C : Finset (Fin t × ZMod e)} (k : ZMod e) : ix e (addp C k) = ix e C := ix_image fun _ => rfl

/-- A token is free if no element of the group
with a nonzero turn fixes it. The orbits of the free tokens have the numbers `0, ..., t - 1`; the number `t` marks the tokens that are not free. -/
structure Cls (e : ℕ) (j' q' : ℤ) (u ν : Equiv.Perm Tok) (t : ℕ) (a : Fin (t + 1) → ℕ) (cl : Tok → Fin (t + 1) × ZMod e) : Prop where
  act : ∀ s b l, (cl l).1 ≠ Fin.last t → cl (GA u ν s b l) = ((cl l).1, (cl l).2 + ((s * j' + b * q' : ℤ) : ZMod e))
  cen : ∀ l, (cl l).1 = Fin.last t ↔ ∃ s b, GA u ν s b l = l ∧ ((s * j' + b * q' : ℤ) : ZMod e) ≠ 0
  conn : ∀ l l', (cl l).1 ≠ Fin.last t → (cl l).1 = (cl l').1 → ∃ s b, GA u ν s b l = l'
  card : ∀ i p, i ≠ Fin.last t → (Finset.univ.filter fun l => cl l = (i, p)).card = a i
  pos : ∀ i, i ≠ Fin.last t → 1 ≤ a i

theorem cls_exists (hc : Commute u ν) {e : ℕ} (he : 1 ≤ e) {j' q' : ℤ} (hco : ∃ x y z : ℤ, x * j' + y * q' + z * e = 1) (R : ℕ) :
    ∃ t a cl, Cls e j' q' u ν t a cl ∧ a (Fin.last t) = R ∧ e * (∑ i : Fin t, a i.castSucc) = (Finset.univ.filter fun l => (cl l).1 ≠ Fin.last t).card := by
  classical
  have : NeZero e := ⟨by omega⟩
  let κ : ℤ → ℤ → ZMod e := fun s b => ((s * j' + b * q' : ℤ) : ZMod e)
  have hκ : ∀ s b s' b', κ (s + s') (b + b') = κ s b + κ s' b' := by intro s b s' b'; simp only [κ]; push_cast; ring
  have hκn : ∀ s b, κ (-s) (-b) = -κ s b := by intro s b; simp only [κ]; push_cast; ring
  let Fr : Tok → Prop := fun l => ∀ s b, GA u ν s b l = l → κ s b = 0
  have hFr : ∀ s b l, Fr l → Fr (GA u ν s b l) := by
    intro s b l h s' b' h'
    apply h
    have : (GA u ν s b)⁻¹ * GA u ν s' b' * GA u ν s b = GA u ν s' b' := by
      rw [← GA_neg hc, ← GA_add hc, ← GA_add hc]; congr 1 <;> ring
    rw [← this, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h']; simp
  let r : Setoid {l // Fr l} := ⟨fun l l' => ∃ s b : ℤ, GA u ν s b l.1 = l'.1, ⟨fun l => ⟨0, 0, by rw [GA_zero]; rfl⟩, by
    rintro l l' ⟨s, b, h⟩
    exact ⟨-s, -b, by rw [GA_neg hc, ← h]; simp⟩, by
    rintro l l' l'' ⟨s, b, h⟩ ⟨s', b', h'⟩
    exact ⟨s' + s, b' + b, by rw [GA_add hc, Equiv.Perm.mul_apply, h, h']⟩⟩⟩
  let Q := Quotient r
  let _ : Fintype Q := Fintype.ofFinite Q
  let ε : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let t := Fintype.card Q
  have hrep : ∀ l : {l // Fr l}, ∃ p : ℤ × ℤ, GA u ν p.1 p.2 (Quotient.out (Quotient.mk r l)).1 = l.1 := by
    intro l
    obtain ⟨s, b, h⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk r l))
    exact ⟨(s, b), h⟩
  choose p hp using hrep
  let cl : Tok → Fin (t + 1) × ZMod e := fun l => if h : Fr l then ((ε (Quotient.mk r ⟨l, h⟩)).castSucc, κ (p ⟨l, h⟩).1 (p ⟨l, h⟩).2) else (Fin.last t, 0)
  have clF : ∀ l (h : Fr l), cl l = ((ε (Quotient.mk r ⟨l, h⟩)).castSucc, κ (p ⟨l, h⟩).1 (p ⟨l, h⟩).2) := fun l h => dite_eq_left h
  have clN : ∀ l, ¬ Fr l → cl l = (Fin.last t, 0) := fun l h => dite_eq_right h
  have hlast : ∀ l, (cl l).1 = Fin.last t ↔ ¬ Fr l := by
    intro l
    by_cases h : Fr l
    · rw [clF l h]; exact iff_of_false (Fin.castSucc_lt_last _).ne (not_not.2 h)
    · rw [clN l h]; exact iff_of_true rfl h
  have hcl : ∀ l (h : Fr l) s b, GA u ν s b (Quotient.out (Quotient.mk r ⟨l, h⟩)).1 = l → (cl l).2 = κ s b := by
    intro l h s b h1
    have h2 : GA u ν (-(p ⟨l, h⟩).1 + s) (-(p ⟨l, h⟩).2 + b) (Quotient.out (Quotient.mk r ⟨l, h⟩)).1 = (Quotient.out (Quotient.mk r ⟨l, h⟩)).1 := by
      rw [GA_add hc, Equiv.Perm.mul_apply, h1, GA_neg hc]
      exact Equiv.Perm.inv_eq_iff_eq.2 (hp ⟨l, h⟩).symm
    have h3 := (Quotient.out (Quotient.mk r ⟨l, h⟩)).2 _ _ h2
    rw [hκ, hκn, neg_add_eq_zero] at h3
    rw [clF l h]; exact h3
  have hact : ∀ (s b : ℤ) l, Fr l → cl (GA u ν s b l) = ((cl l).1, (cl l).2 + κ s b) := by
    intro s b l h
    have h' := hFr s b l h
    have hq : Quotient.mk r ⟨GA u ν s b l, h'⟩ = Quotient.mk r ⟨l, h⟩ := (Quotient.sound ⟨s, b, rfl⟩ : Quotient.mk r ⟨l, h⟩ = _).symm
    refine Prod.ext ?_ ?_
    · rw [clF _ h', clF l h]; simp only; rw [hq]
    · rw [hcl (GA u ν s b l) h' (s + (p ⟨l, h⟩).1) (b + (p ⟨l, h⟩).2) (by rw [hq, GA_add hc, Equiv.Perm.mul_apply, hp ⟨l, h⟩]), hκ, clF l h]
      exact add_comm _ _
  have hconn : ∀ l l', Fr l → (cl l).1 = (cl l').1 → ∃ s b : ℤ, GA u ν s b l = l' := by
    intro l l' h h1
    have h' : Fr l' := by by_contra h'; rw [(hlast l').2 h'] at h1; exact (hlast l).1 h1 h
    rw [clF l h, clF l' h'] at h1
    exact Quotient.exact (ε.injective (Fin.castSucc_injective _ h1))
  let a : Fin (t + 1) → ℕ := fun i => if i = Fin.last t then R else (Finset.univ.filter fun l => cl l = (i, 0)).card
  have hall : ∀ q : ZMod e, ∃ s b : ℤ, κ s b = q := by
    intro q
    obtain ⟨x, y, z, hxy⟩ := hco
    refine ⟨x * q.val, y * q.val, ?_⟩
    have : (x * q.val * j' + y * q.val * q' : ℤ) = (q.val : ℤ) - z * q.val * e := by linear_combination (q.val : ℤ) * hxy
    simp only [κ]; rw [this]; push_cast; simp
  have hcard : ∀ i (q : ZMod e), i ≠ Fin.last t → (Finset.univ.filter fun l => cl l = (i, q)).card = a i := by
    intro i q hi
    obtain ⟨s, b, hsb⟩ := hall q
    have hfr : ∀ l q, cl l = (i, q) → Fr l := by
      intro l q h; by_contra h'; rw [clN l h'] at h; exact hi (congrArg Prod.fst h).symm
    have : (Finset.univ.filter fun l => cl l = (i, q)) = (Finset.univ.filter fun l => cl l = (i, 0)).image (GA u ν s b) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hl
        refine ⟨GA u ν (-s) (-b) l, ?_, by rw [GA_neg hc]; simp⟩
        rw [hact _ _ _ (hfr _ _ hl), hl, hκn, hsb, add_neg_cancel]
      · rintro ⟨l, hl, rfl⟩
        rw [hact _ _ _ (hfr _ _ hl), hl, hsb, zero_add]
    rw [this, Finset.card_image_of_injective _ (GA u ν s b).injective]
    exact (ite_eq_right hi).symm
  refine ⟨t, a, cl, ⟨fun s b l h => hact s b l (by by_contra h'; exact h ((hlast l).2 h')), fun l => ?_, fun l l' h h' => hconn l l' (by by_contra h''; exact h ((hlast l).2 h'')) h',
    fun i p hi => hcard i p hi, fun i hi => ?_⟩, ite_eq_left rfl, ?_⟩
  · rw [hlast]; simp only [Fr, not_forall]
    constructor
    · rintro ⟨s, b, h1, h2⟩; exact ⟨s, b, h1, h2⟩
    · rintro ⟨s, b, h1, h2⟩; exact ⟨s, b, h1, h2⟩
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin t, i = i'.castSucc := ⟨i.castPred hi, by simp⟩
    rw [← hcard _ 0 hi]
    let l := Quotient.out (ε.symm i')
    have hq : Quotient.mk r ⟨l.1, l.2⟩ = ε.symm i' := Quotient.out_eq _
    refine Finset.card_pos.2 ⟨l.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩⟩
    · rw [clF _ l.2]; simp only; rw [hq, ε.apply_symm_apply]
    · rw [hcl _ l.2 0 0 (by rw [GA_zero, hq]; rfl)]; simp [κ]
  · have h1 : (Finset.univ.filter fun l => (cl l).1 ≠ Fin.last t).card = ∑ σ : Fin t × ZMod e, a σ.1.castSucc := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun l => cl l) (t := (Finset.univ : Finset (Fin t × ZMod e)).image fun σ => (σ.1.castSucc, σ.2))]
      · rw [Finset.sum_image (by rintro ⟨i, p⟩ _ ⟨i', p'⟩ _ h; simp only [Prod.mk.injEq, Fin.castSucc_inj] at h; exact Prod.ext h.1 h.2)]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← hcard _ σ.2 (Fin.castSucc_lt_last σ.1).ne, Finset.filter_filter]
        congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (Fin.castSucc_lt_last _).ne, h⟩⟩
      · intro l hl
        have hl : (cl l).1 ≠ Fin.last t := by simpa using hl
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨((cl l).1.castPred hl, (cl l).2), Finset.mem_univ _, by simp⟩)
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [Finset.mul_sum]

end Group
end L85Row

namespace L85Row

open L85Punct L85Flag HXL85FLAG

/-- The polygon has `N = M e` edges. `Sh p x L S`: the vertex `p` of `Y` is a diagonal, one side
of it starts at the vertex number `x` of the polygon and has `L` edges, and the tokens `S` are assigned to this side. `Inv` says that a set of vertices is invariant
under the group, which is generated by (turn by `M j'`, `u`) and (turn by `M q'`, `ν`). -/
structure CutModel {U Tok : Type} [DecidableEq U] [Fintype Tok] [DecidableEq Tok] (Y : Finset (Finset U)) (Inv : Finset U → Prop) (N M e : ℕ) (j' q' : ℤ)
    (u ν : Equiv.Perm Tok) (Sh : U → ℤ → ℕ → Finset Tok → Prop) : Prop where
  hN : N = M * e
  hM : 1 ≤ M
  he : 2 ≤ e
  co : ∃ x y z : ℤ, x * j' + y * q' + z * e = 1
  comm : Commute u ν
  per : ∀ {p x x' L S}, Sh p x L S → x' ≡ x [ZMOD N] → Sh p x' L S
  uniq : ∀ {p p' x L S}, Sh p x L S → Sh p' x L S → p = p'
  card : ∀ {p x L S}, Sh p x L S → S.card + 1 = L ∧ 2 ≤ L
  pos : ∀ {p x L S x' L' S'}, Sh p x L S → Sh p x' L' S' → L ≤ M → 2 * L' ≤ N →
    (∀ s b, ((s * j' + b * q' : ℤ) : ZMod e) ≠ 0 → Disjoint S (S.image (GA u ν s b))) →
    L' = L ∧ ∃ s b, x' ≡ x + M * (s * j' + b * q') [ZMOD N] ∧ S' = S.image (GA u ν s b)
  ex : ∀ x L S, 2 ≤ L → L ≤ M → S.card + 1 = L → (∀ s b, ((s * j' + b * q' : ℤ) : ZMod e) ≠ 0 → Disjoint S (S.image (GA u ν s b))) → ∃ p, Sh p x L S
  down : ∀ σ ∈ Y, ∀ σ' ⊆ σ, σ' ∈ Y
  pair : ∀ {σ}, σ ∈ Y → ∀ {p p' x L S x' L' S'}, p ∈ σ → p' ∈ σ → Sh p x L S → Sh p' x' L' S' → 2 * L ≤ N → 2 * L' ≤ N → x ≤ x' →
    (x' + L' ≤ x + L ∧ S' ⊆ S) ∨ (x' = x ∧ x + L ≤ x' + L' ∧ S ⊆ S') ∨ (x + L ≤ x' ∧ (x' + L' ≤ x + N → Disjoint S S'))
  face : ∀ σ : Finset U, (∀ p ∈ σ, ∃ x L S, Sh p x L S ∧ 2 * L ≤ N) →
    (∀ p ∈ σ, ∀ p' ∈ σ, ∀ {x L S x' L' S'}, Sh p x L S → Sh p' x' L' S' → 2 * L ≤ N → 2 * L' ≤ N → x ≤ x' →
      (x' + L' ≤ x + L ∧ S' ⊆ S) ∨ (x' = x ∧ x + L ≤ x' + L' ∧ S ⊆ S') ∨ (x + L ≤ x' ∧ (x' + L' ≤ x + N → Disjoint S S'))) → σ ∈ Y
  short : ∀ {σ}, σ ∈ Y → Inv σ → ∀ p ∈ σ, ∃ x L S, Sh p x L S ∧ 2 * L ≤ N
  mv : ∀ {σ}, σ ∈ Y → Inv σ → ∀ {p x L S}, p ∈ σ → Sh p x L S → 2 * L ≤ N → ∀ s b, ∃ p' ∈ σ, Sh p' (x + M * (s * j' + b * q')) L (S.image (GA u ν s b))
  mvc : ∀ {σ}, σ ∈ Y → (∀ p ∈ σ, ∃ x L S, Sh p x L S ∧ 2 * L ≤ N ∧ ∀ s b, ∃ p' ∈ σ, Sh p' (x + M * (s * j' + b * q')) L (S.image (GA u ν s b))) → Inv σ

section Data

variable {t M e : ℕ} {a : Fin (t + 1) → ℕ}

/-- the first gap of a cut in the lift that touches the base -/
def st {S : Type} (M : ℕ) : Arc S → ℤ
  | .cut lo _ _ => lo
  | .over _ hi _ => hi - M
  | .ray g _ => g

/-- the number of edges below a cut -/
def ln {S : Type} (M : ℕ) : Arc S → ℕ
  | .cut lo hi _ => hi - lo
  | .over lo hi _ => lo + M - hi
  | .ray _ _ => 0

/-- the symbols of a datum -/
def cs {S : Type} : Arc S → Finset S
  | .cut _ _ C => C
  | .over _ _ C => C
  | .ray _ C => C

/-- a set of classes that a cut can carry -/
def Gd (t e : ℕ) (C : Finset (Fin (t + 1) × ZMod e)) : Prop := C.Nonempty ∧ Once e C ∧ ∀ s ∈ C, s.1 ≠ Fin.last t

theorem gd_addp {C : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) (k : ZMod e) : Gd t e (addp C k) :=
  ⟨h.1.image _, once_addp h.2.1 k, fun s hs => h.2.2 (s.1, s.2 - k) (mem_addp.1 hs)⟩

/-- a valid cut in numbers -/
theorem cut_num (hsz : size a (Finset.univ : Finset (Fin (t + 1))) = M) {c : Arc (Fin (t + 1) × ZMod e)} (hv : Valid a e Finset.univ c) (ho : Ok t e c)
    (hpos : ∀ i, 1 ≤ a i) :
    -(M : ℤ) ≤ st M c ∧ st M c < M ∧ ln M c = 1 + wt a e (cs c) ∧ 2 ≤ ln M c ∧ ln M c ≤ M ∧ Gd t e (cs c) ∧ 0 ≤ st M c + ln M c ∧ (0 ≤ st M c → st M c + ln M c < M) := by
  have hone : ∀ {C : Finset (Fin (t + 1) × ZMod e)}, C.Nonempty → 1 ≤ wt a e C := fun ⟨s, hs⟩ => le_trans (hpos s.1) (wt_le_of_mem hs)
  cases c with
  | ray => exact ho.elim
  | cut lo hi C =>
    simp only [Valid, hsz] at hv
    have := hone hv.2.2.1
    simp only [st, ln, cs]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ⟨hv.2.2.1, hv.2.2.2.1, ho⟩, by omega, fun _ => by omega⟩
  | «over» lo hi C =>
    simp only [Valid, hsz] at hv
    have := hone hv.2.2.2.1
    simp only [st, ln, cs]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ⟨hv.2.2.2.1, hv.2.2.2.2.1, ho⟩, by omega, fun _ => by omega⟩

/-- each side of length at most `M` with classes is a datum in some shift -/
theorem datum (hsz : size a (Finset.univ : Finset (Fin (t + 1))) = M) (hM : 1 ≤ M) {x : ℤ} {L : ℕ} {C : Finset (Fin (t + 1) × ZMod e)}
    (hL : L = 1 + wt a e C) (hLM : L ≤ M) (hC : Gd t e C) :
    ∃ (c : Arc (Fin (t + 1) × ZMod e)) (k : ℤ), Valid a e Finset.univ c ∧ Ok t e c ∧ x = st M c + M * k ∧ L = ln M c ∧ C = addp (cs c) (k : ZMod e) := by
  have e0 := Int.emod_nonneg x (show (M : ℤ) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos x (show (0 : ℤ) < M by omega)
  have e2 := Int.emod_add_mul_ediv x (M : ℤ)
  set r := x % (M : ℤ) with hr
  set m := x / (M : ℤ) with hm
  have gsh : ∀ k : ZMod e, wt a e (addp C k) = wt a e C := wt_addp hC.2.1
  by_cases h : r + L < M
  · refine ⟨.cut r.toNat (r.toNat + L) (addp C (-(m : ZMod e))), m, ?_, (gd_addp hC _).2.2, ?_, ?_, ?_⟩
    · simp only [Valid, hsz]
      exact ⟨by omega, by rw [gsh]; omega, (gd_addp hC _).1, (gd_addp hC _).2.1, Finset.subset_univ _⟩
    · simp only [st]; rw [Int.toNat_of_nonneg e0]; linarith
    · simp only [ln]; omega
    · simp only [cs]; rw [addp_add, neg_add_cancel, addp_zero]
  · refine ⟨.over (r.toNat + L - M) r.toNat (addp C (-((m + 1 : ℤ) : ZMod e))), m + 1, ?_, (gd_addp hC _).2.2, ?_, ?_, ?_⟩
    · simp only [Valid, hsz]
      exact ⟨by omega, by omega, by rw [gsh]; omega, (gd_addp hC _).1, (gd_addp hC _).2.1, Finset.subset_univ _⟩
    · simp only [st]; rw [Int.toNat_of_nonneg e0]; linear_combination -e2
    · simp only [ln]; omega
    · simp only [cs]; rw [addp_add, neg_add_cancel, addp_zero]

/-- a datum is determined by its place, up to turns -/
theorem datum_uniq (hsz : size a (Finset.univ : Finset (Fin (t + 1))) = M) (hM : 1 ≤ M) (hpos : ∀ i, 1 ≤ a i) {c c' : Arc (Fin (t + 1) × ZMod e)}
    (hv : Valid a e Finset.univ c) (ho : Ok t e c) (hv' : Valid a e Finset.univ c') (ho' : Ok t e c') {K : ℤ} (h1 : st M c' = st M c + M * K) (h2 : ln M c' = ln M c)
    (h3 : cs c' = addp (cs c) (K : ZMod e)) : c = c' := by
  have b1 := cut_num hsz hv ho hpos
  have b2 := cut_num hsz hv' ho' hpos
  have hK : K = 0 := by
    rcases lt_trichotomy K 0 with h | h | h
    · exfalso
      have : (M : ℤ) * K ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h4 := b1.2.2.2.2.2.2.2 (by omega)
      have h5 := b2.2.2.2.2.2.2.1
      rw [h2] at h5; omega
    · exact h
    · exfalso
      have : (M : ℤ) * 1 ≤ M * K := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h4 := b2.2.2.2.2.2.2.2 (by omega)
      have h5 := b1.2.2.2.2.2.2.1
      rw [h2] at h4; omega
  subst hK
  rw [mul_zero, add_zero] at h1
  rw [Int.cast_zero, addp_zero] at h3
  cases c with
  | ray => exact ho.elim
  | cut lo hi C =>
    cases c' with
    | ray => exact ho'.elim
    | cut lo' hi' C' =>
      simp only [Valid, hsz] at hv hv'; simp only [st] at h1; simp only [ln] at h2; simp only [cs] at h3; subst h3
      simp only [Arc.cut.injEq, and_true]; omega
    | «over» lo' hi' C' => simp only [Valid, hsz] at hv hv'; simp only [st] at h1; omega
  | «over» lo hi C =>
    cases c' with
    | ray => exact ho'.elim
    | cut lo' hi' C' => simp only [Valid, hsz] at hv hv'; simp only [st] at h1; omega
    | «over» lo' hi' C' =>
      simp only [Valid, hsz] at hv hv'; simp only [st] at h1; simp only [ln] at h2; simp only [cs] at h3; subst h3
      simp only [Arc.over.injEq, and_true]; omega

/-- the relation of two cuts in the shift `k` -/
def Ins (M : ℕ) (c c' : Arc (Fin (t + 1) × ZMod e)) (k : ℤ) : Prop :=
  st M c ≤ st M c' + M * k ∧ st M c' + M * k + ln M c' ≤ st M c + ln M c ∧ addp (cs c') (k : ZMod e) ⊆ cs c
def Out (M : ℕ) (c c' : Arc (Fin (t + 1) × ZMod e)) (k : ℤ) : Prop :=
  st M c' + M * k ≤ st M c ∧ st M c + ln M c ≤ st M c' + M * k + ln M c' ∧ cs c ⊆ addp (cs c') (k : ZMod e)
def Apart (M : ℕ) (c c' : Arc (Fin (t + 1) × ZMod e)) (k : ℤ) : Prop :=
  st M c + ln M c ≤ st M c' + M * k ∨ st M c' + M * k + ln M c' ≤ st M c

def Rl (M : ℕ) (c c' : Arc (Fin (t + 1) × ZMod e)) : Prop :=
  (∀ k : ℤ, Ins M c c' k ∨ Out M c c' k ∨ Apart M c c' k) ∧
    ∀ k : ZMod e, ¬ Disjoint (cs c) (addp (cs c') k) → ∃ k0 : ℤ, (k0 : ZMod e) = k ∧ (Ins M c c' k0 ∨ Out M c c' k0)

theorem rl_symm {c c' : Arc (Fin (t + 1) × ZMod e)} (h : Rl M c c') : Rl M c' c := by
  have key : ∀ k : ℤ, (Ins M c c' (-k) → Out M c' c k) ∧ (Out M c c' (-k) → Ins M c' c k) ∧ (Apart M c c' (-k) → Apart M c' c k) := by
    intro k
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, ?_⟩, fun h => ?_⟩
    · have := addp_flip h3; push_cast at this; rwa [neg_neg] at this
    · have := addp_mono h3 (k : ZMod e); push_cast at this; rwa [addp_add, neg_add_cancel, addp_zero] at this
    · unfold Apart at h ⊢
      rcases h with h | h
      · right; linarith
      · left; linarith
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rcases h.1 (-k) with h1 | h1 | h1
    · exact .inr (.inl ((key k).1 h1))
    · exact .inl ((key k).2.1 h1)
    · exact .inr (.inr ((key k).2.2 h1))
  · obtain ⟨k0, h1, h2⟩ := h.2 (-k) (by
      intro hd; apply hk
      rw [Finset.disjoint_left] at hd ⊢
      intro s h3 h4
      exact hd (mem_addp.1 h4) (mem_addp.2 (by simpa using h3)))
    refine ⟨-k0, by rw [Int.cast_neg, h1, neg_neg], ?_⟩
    have := key (-k0)
    rw [neg_neg] at this
    rcases h2 with h2 | h2
    · exact .inr (this.1 h2)
    · exact .inl (this.2.1 h2)

/-- two cuts that fit are nested or apart in each shift -/
theorem rl (hsz : size a (Finset.univ : Finset (Fin (t + 1))) = M) (hM : 1 ≤ M) (hpos : ∀ i, 1 ≤ a i) {c c' : Arc (Fin (t + 1) × ZMod e)} (hc : Ok t e c) (hc' : Ok t e c')
    (v : Valid a e Finset.univ c) (v' : Valid a e Finset.univ c') (hf : Fit a e c c') : Rl M c c' := by
  have hone : ∀ {C : Finset (Fin (t + 1) × ZMod e)}, C.Nonempty → 1 ≤ wt a e C := fun ⟨s, hs⟩ => le_trans (hpos s.1) (wt_le_of_mem hs)
  have mul_le : ∀ {k k' : ℤ}, k ≤ k' → (M : ℤ) * k ≤ M * k' := fun h => mul_le_mul_of_nonneg_left h (by omega)
  have hnest : ∀ {C C' : Finset (Fin (t + 1) × ZMod e)} {k k0 : ZMod e}, Once e C → addp C' k0 ⊆ C → ¬ Disjoint C (addp C' k) → k0 = k := by
    intro C C' k k0 h1 h2 h3
    rw [Finset.not_disjoint_iff] at h3
    obtain ⟨⟨i, p⟩, h4, h5⟩ := h3
    have h5 := mem_addp.1 h5
    have h6 : (i, p - k + k0) ∈ C := h2 (mem_addp.2 (by simpa using h5))
    have := congrArg Prod.snd (h1 _ h6 _ h4 rfl)
    simp only at this; linear_combination this
  have hnest' : ∀ {C C' : Finset (Fin (t + 1) × ZMod e)} {k k0 : ZMod e}, Once e C' → C ⊆ addp C' k0 → ¬ Disjoint C (addp C' k) → k0 = k := by
    intro C C' k k0 h1 h2 h3
    rw [Finset.not_disjoint_iff] at h3
    obtain ⟨⟨i, p⟩, h4, h5⟩ := h3
    have h5 := mem_addp.1 h5
    have h6 := mem_addp.1 (h2 h4)
    have := congrArg Prod.snd (h1 _ h6 _ h5 rfl)
    simp only at this; linear_combination -this
  have hix : ∀ {C C' : Finset (Fin (t + 1) × ZMod e)} {k : ZMod e}, Disjoint (ix e C) (ix e C') → Disjoint C (addp C' k) := by
    intro C C' k h
    rw [Finset.disjoint_left] at h ⊢
    intro s h1 h2
    exact h (mem_ix.2 ⟨s, h1, rfl⟩) (mem_ix.2 ⟨_, mem_addp.1 h2, rfl⟩)
  have z0 : ((0 : ℤ) : ZMod e) = 0 := Int.cast_zero
  have farM : ∀ k : ℤ, (1 ≤ k → (M : ℤ) ≤ M * k) ∧ (k ≤ -1 → (M : ℤ) * k ≤ -M) ∧ (2 ≤ k → 2 * (M : ℤ) ≤ M * k) := fun k =>
    ⟨fun h => by have := mul_le h; linarith, fun h => by have := mul_le h; linarith, fun h => by have := mul_le h; linarith⟩
  have co : ∀ lo hi C lo' hi' C', Valid a e Finset.univ (.cut lo hi C) → Valid a e Finset.univ (.over lo' hi' C') → Fit a e (.cut lo hi C) (.over lo' hi' C') →
      Rl M (Arc.cut lo hi C) (Arc.over lo' hi' C') := by
    intro lo hi C lo' hi' C' v v' hf
    simp only [Valid, hsz] at v v'
    simp only [Fit] at hf
    have q1 := hone v.2.2.1
    have hk : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → Apart M (Arc.cut lo hi C) (Arc.over lo' hi' C') k := by
      intro k h0 h1
      simp only [Apart, st, ln]
      rcases lt_or_gt_of_ne h0 with h | h
      · have := (farM k).2.1 (by omega); right; omega
      · have := (farM k).2.2 (by omega); left; omega
    rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3⟩
    · have h0 : Out M (Arc.cut lo hi C) (Arc.over lo' hi' C') 0 := ⟨by simp only [st]; omega, by simp only [st, ln]; omega, by simp only [cs]; rw [z0, addp_zero]; exact f2⟩
      refine ⟨fun k => ?_, fun k h3 => ⟨0, hnest' v'.2.2.2.2.1 h0.2.2 h3, .inr h0⟩⟩
      by_cases k0 : k = 0
      · subst k0; exact .inr (.inl h0)
      by_cases k1 : k = 1
      · subst k1; right; right; left; simp only [st, ln]; omega
      exact .inr (.inr (hk k k0 k1))
    · have h0 : Out M (Arc.cut lo hi C) (Arc.over lo' hi' C') 1 := by
        refine ⟨by simp only [st]; omega, by simp only [st, ln]; omega, ?_⟩
        simp only [cs]
        have := addp_flip (addp_bk C ▸ f2)
        rwa [neg_neg, ← Int.cast_one] at this
      refine ⟨fun k => ?_, fun k h3 => ⟨1, hnest' v'.2.2.2.2.1 h0.2.2 h3, .inr h0⟩⟩
      by_cases k0 : k = 0
      · subst k0; right; right; right; simp only [st, ln]; omega
      by_cases k1 : k = 1
      · subst k1; exact .inr (.inl h0)
      exact .inr (.inr (hk k k0 k1))
    · refine ⟨fun k => ?_, fun k h3 => absurd (hix f3) h3⟩
      by_cases k0 : k = 0
      · subst k0; right; right; right; simp only [st, ln]; omega
      by_cases k1 : k = 1
      · subst k1; right; right; left; simp only [st, ln]; omega
      exact .inr (.inr (hk k k0 k1))
  cases c with
  | ray => exact hc.elim
  | cut lo hi C =>
    cases c' with
    | ray => exact hc'.elim
    | «over» lo' hi' C' => exact co _ _ _ _ _ _ v v' hf
    | cut lo' hi' C' =>
      simp only [Valid, hsz] at v v'
      simp only [Fit] at hf
      have q1 := hone v.2.2.1
      have q2 := hone v'.2.2.1
      have hk : ∀ k : ℤ, k ≠ 0 → Apart M (Arc.cut lo hi C) (Arc.cut lo' hi' C') k := by
        intro k h0
        simp only [Apart, st, ln]
        rcases lt_or_gt_of_ne h0 with h | h
        · have := (farM k).2.1 (by omega); right; omega
        · have := (farM k).1 (by omega); left; omega
      rcases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f3⟩
      · have h0 : Ins M (Arc.cut lo hi C) (Arc.cut lo' hi' C') 0 := ⟨by simp only [st]; omega, by simp only [st, ln]; omega, by simp only [cs]; rw [z0, addp_zero]; exact f3⟩
        refine ⟨fun k => ?_, fun k h3 => ⟨0, hnest v.2.2.2.1 h0.2.2 h3, .inl h0⟩⟩
        by_cases k0 : k = 0
        · subst k0; exact .inl h0
        exact .inr (.inr (hk k k0))
      · have h0 : Out M (Arc.cut lo hi C) (Arc.cut lo' hi' C') 0 := ⟨by simp only [st]; omega, by simp only [st, ln]; omega, by simp only [cs]; rw [z0, addp_zero]; exact f3⟩
        refine ⟨fun k => ?_, fun k h3 => ⟨0, hnest' v'.2.2.2.1 h0.2.2 h3, .inr h0⟩⟩
        by_cases k0 : k = 0
        · subst k0; exact .inr (.inl h0)
        exact .inr (.inr (hk k k0))
      · refine ⟨fun k => ?_, fun k h3 => absurd (hix f3) h3⟩
        by_cases k0 : k = 0
        · subst k0; right; right; simp only [Apart, st, ln]; omega
        exact .inr (.inr (hk k k0))
  | «over» lo hi C =>
    cases c' with
    | ray => exact hc'.elim
    | cut lo' hi' C' => exact rl_symm (co _ _ _ _ _ _ v' v (fit_symm hf))
    | «over» lo' hi' C' =>
      simp only [Valid, hsz] at v v'
      simp only [Fit] at hf
      have hk : ∀ k : ℤ, k ≠ 0 → Apart M (Arc.over lo hi C) (Arc.over lo' hi' C') k := by
        intro k h0
        simp only [Apart, st, ln]
        rcases lt_or_gt_of_ne h0 with h | h
        · have := (farM k).2.1 (by omega); right; omega
        · have := (farM k).1 (by omega); left; omega
      rcases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
      · have h0 : Out M (Arc.over lo hi C) (Arc.over lo' hi' C') 0 := ⟨by simp only [st]; omega, by simp only [st, ln]; omega, by simp only [cs]; rw [z0, addp_zero]; exact f3⟩
        refine ⟨fun k => ?_, fun k h3 => ⟨0, hnest' v'.2.2.2.2.1 h0.2.2 h3, .inr h0⟩⟩
        by_cases k0 : k = 0
        · subst k0; exact .inr (.inl h0)
        exact .inr (.inr (hk k k0))
      · have h0 : Ins M (Arc.over lo hi C) (Arc.over lo' hi' C') 0 := ⟨by simp only [st]; omega, by simp only [st, ln]; omega, by simp only [cs]; rw [z0, addp_zero]; exact f3⟩
        refine ⟨fun k => ?_, fun k h3 => ⟨0, hnest v.2.2.2.2.1 h0.2.2 h3, .inl h0⟩⟩
        by_cases k0 : k = 0
        · subst k0; exact .inl h0
        exact .inr (.inr (hk k k0))

end Data

end L85Row

namespace L85Row

open L85Punct L85Flag HXL85FLAG

variable {U Tok : Type} [DecidableEq U] [Fintype Tok] [DecidableEq Tok] {Y : Finset (Finset U)} {Inv : Finset U → Prop} {N M e : ℕ} {j' q' : ℤ}
  {u ν : Equiv.Perm Tok} {Sh : U → ℤ → ℕ → Finset Tok → Prop}

section Cl
variable {t : ℕ} {a : Fin (t + 1) → ℕ} {cl : Tok → Fin (t + 1) × ZMod e} (hc : Cls e j' q' u ν t a cl)
include hc

theorem Cls.surj {σ : Fin (t + 1) × ZMod e} (h : σ.1 ≠ Fin.last t) : ∃ l, cl l = σ := by
  have : 0 < (Finset.univ.filter fun l => cl l = (σ.1, σ.2)).card := by rw [hc.card _ _ h]; exact hc.pos _ h
  obtain ⟨l, hl⟩ := Finset.card_pos.1 this
  exact ⟨l, (Finset.mem_filter.1 hl).2⟩

theorem Cls.wt_pre {C : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) : (pre cl C).card = wt a e C := by
  rw [Finset.card_eq_sum_card_fiberwise (f := cl) (t := C) (fun l hl => Finset.mem_coe.2 (mem_pre.1 (Finset.mem_coe.1 hl)))]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← hc.card σ.1 σ.2 (h.2.2 σ hσ)]
  congr 1; ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pre]
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hσ, h⟩⟩

theorem Cls.pre_image {C : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) (hcm : Commute u ν) (s b : ℤ) :
    (pre cl C).image (GA u ν s b) = pre cl (addp C ((s * j' + b * q' : ℤ) : ZMod e)) := by
  ext l
  rw [Finset.mem_image, mem_pre, mem_addp]
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl := mem_pre.1 hl
    rw [hc.act _ _ _ (h.2.2 _ hl)]; simpa using hl
  · intro hl
    have h1 : (cl l).1 ≠ Fin.last t := h.2.2 ((cl l).1, (cl l).2 - ((s * j' + b * q' : ℤ) : ZMod e)) hl
    refine ⟨GA u ν (-s) (-b) l, mem_pre.2 ?_, by rw [GA_neg hcm]; simp⟩
    rw [hc.act _ _ _ h1]
    rwa [show (-s * j' + -b * q' : ℤ) = -(s * j' + b * q') by ring, Int.cast_neg, ← sub_eq_add_neg]

theorem Cls.pre_sub {C C' : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) (hs : pre cl C ⊆ pre cl C') : C ⊆ C' := by
  intro σ hσ
  obtain ⟨l, rfl⟩ := hc.surj (h.2.2 σ hσ)
  exact mem_pre.1 (hs (mem_pre.2 hσ))

theorem Cls.pre_disj {C C' : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) (hs : Disjoint (pre cl C) (pre cl C')) : Disjoint C C' := by
  rw [Finset.disjoint_left] at hs ⊢
  intro σ hσ h'
  obtain ⟨l, rfl⟩ := hc.surj (h.2.2 σ hσ)
  exact hs (mem_pre.2 hσ) (mem_pre.2 h')

omit hc in
theorem pre_mono {C C' : Finset (Fin (t + 1) × ZMod e)} (h : C ⊆ C') : pre cl C ⊆ pre cl C' := fun _ hl => mem_pre.2 (h (mem_pre.1 hl))
omit hc in
theorem pre_dis {C C' : Finset (Fin (t + 1) × ZMod e)} (h : Disjoint C C') : Disjoint (pre cl C) (pre cl C') := by
  rw [Finset.disjoint_left] at h ⊢
  exact fun l h1 h2 => h (mem_pre.1 h1) (mem_pre.1 h2)

theorem Cls.adm {C : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) (hcm : Commute u ν) (s b : ℤ) (hk : ((s * j' + b * q' : ℤ) : ZMod e) ≠ 0) :
    Disjoint (pre cl C) ((pre cl C).image (GA u ν s b)) := by
  rw [hc.pre_image h hcm]
  apply pre_dis
  rw [Finset.disjoint_left]
  intro σ h1 h2
  have h3 := h.2.1 _ h1 _ (mem_addp.1 h2) rfl
  have h4 := congrArg Prod.snd h3
  simp only at h4
  exact hk (by linear_combination h4)
end Cl

section Inv
variable (J : CutModel Y Inv N M e j' q' u ν Sh)
include J

theorem CutModel.sb (k : ℤ) : ∃ s b m : ℤ, s * j' + b * q' = k + e * m := by
  obtain ⟨x, y, z, h⟩ := J.co
  exact ⟨x * k, y * k, -(z * k), by linear_combination k * h⟩

theorem CutModel.nz : (N : ℤ) = M * e := by rw [J.hN]; push_cast; ring

theorem CutModel.sb' (k : ℤ) : ∃ s b : ℤ, ((s * j' + b * q' : ℤ) : ZMod e) = k ∧ ∀ x : ℤ, x + M * (s * j' + b * q') ≡ x + M * k [ZMOD N] := by
  obtain ⟨s, b, m, h⟩ := J.sb k
  refine ⟨s, b, by rw [h]; push_cast; simp, fun x => ?_⟩
  rw [h]
  exact Int.modEq_iff_dvd.2 ⟨-m, by rw [J.nz]; ring⟩

theorem CutModel.half {L : ℕ} (h : L ≤ M) : 2 * L ≤ N := by
  rw [J.hN]; have := J.he
  calc 2 * L ≤ e * L := Nat.mul_le_mul_right _ this
    _ ≤ e * M := Nat.mul_le_mul_left _ h
    _ = M * e := by ring

variable {σ : Finset U} (hσ : σ ∈ Y)
include hσ

theorem CutModel.place {p p' : U} {x : ℤ} {L : ℕ} {S S' : Finset Tok} (hp : p ∈ σ) (hp' : p' ∈ σ) (h : Sh p x L S) (h' : Sh p' x L S') (hL : 2 * L ≤ N) : S = S' := by
  have c1 := J.card h; have c2 := J.card h'
  rcases J.pair hσ hp hp' h h' hL hL le_rfl with h1 | h1 | h1
  · exact (Finset.eq_of_subset_of_card_le h1.2 (by omega)).symm
  · exact Finset.eq_of_subset_of_card_le h1.2.2 (by omega)
  · omega

variable (hI : Inv σ)
include hI

theorem CutModel.mvk {p : U} {x : ℤ} {L : ℕ} {S : Finset Tok} (hp : p ∈ σ) (h : Sh p x L S) (hL : 2 * L ≤ N) (s b k : ℤ) (hk : ((s * j' + b * q' : ℤ) : ZMod e) = k) :
    ∃ p' ∈ σ, Sh p' (x + M * k) L (S.image (GA u ν s b)) := by
  obtain ⟨p', h1, h2⟩ := J.mv hσ hI hp h hL s b
  refine ⟨p', h1, J.per h2 ?_⟩
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hk
  exact Int.modEq_iff_dvd.2 ⟨-m, by rw [J.nz]; linear_combination -(M : ℤ) * hm⟩

theorem CutModel.lenM {p : U} {x : ℤ} {L : ℕ} {S : Finset Tok} (hp : p ∈ σ) (h : Sh p x L S) (hL : 2 * L ≤ N) : L ≤ M := by
  have hM := J.hM
  obtain ⟨s, b, h1, _⟩ := J.sb' 1
  obtain ⟨p', hp', h'⟩ := J.mvk hσ hI hp h hL s b 1 h1
  have c1 := J.card h
  rcases J.pair hσ hp hp' h h' hL hL (by omega) with h2 | h2 | h2 <;> omega

theorem CutModel.trans_disj {p : U} {x : ℤ} {L : ℕ} {S : Finset Tok} (hp : p ∈ σ) (h : Sh p x L S) (hL : 2 * L ≤ N) (s b : ℤ) (hk : ((s * j' + b * q' : ℤ) : ZMod e) ≠ 0) :
    Disjoint S (S.image (GA u ν s b)) := by
  have hM := J.hM; have he := J.he
  have hLM := J.lenM hσ hI hp h hL
  have c1 := J.card h
  set k := s * j' + b * q' with hkd
  have e0 := Int.emod_nonneg k (show (e : ℤ) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos k (show (0 : ℤ) < e by omega)
  have e3 : (k : ZMod e) = ((k % (e : ℤ) : ℤ) : ZMod e) := by simp
  have e4 : k % (e : ℤ) ≠ 0 := fun h0 => hk (by rw [e3, h0, Int.cast_zero])
  set r := k % (e : ℤ) with hr
  obtain ⟨p', hp', h'⟩ := J.mvk hσ hI hp h hL s b r e3
  have m1 : (M : ℤ) * 1 ≤ M * r := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have m2 : (M : ℤ) * r ≤ M * (e - 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have m3 : (M : ℤ) * (e - 1) = N - M := by rw [J.nz]; ring
  rcases J.pair hσ hp hp' h h' hL hL (by omega) with h2 | h2 | h2
  · omega
  · omega
  · exact h2.2 (by omega)

variable {t : ℕ} {a : Fin (t + 1) → ℕ} {cl : Tok → Fin (t + 1) × ZMod e} (hc : Cls e j' q' u ν t a cl)
include hc

/-- the token set of a side of an invariant face is a union of classes, at most one for each packet -/
theorem CutModel.good {p : U} {x : ℤ} {L : ℕ} {S : Finset Tok} (hp : p ∈ σ) (h : Sh p x L S) (hL : 2 * L ≤ N) : ∃ C, Gd t e C ∧ S = pre cl C := by
  have c1 := J.card h
  have hfree : ∀ l ∈ S, (cl l).1 ≠ Fin.last t := by
    intro l hl h1
    obtain ⟨s, b, h2, h3⟩ := (hc.cen l).1 h1
    exact Finset.disjoint_left.1 (J.trans_disj hσ hI hp h hL s b h3) hl (Finset.mem_image.2 ⟨l, hl, h2⟩)
  have hz : ∀ s b, ∀ l ∈ S, GA u ν s b l ∈ S → ((s * j' + b * q' : ℤ) : ZMod e) = 0 := by
    intro s b l hl h1
    by_contra h3
    exact Finset.disjoint_left.1 (J.trans_disj hσ hI hp h hL s b h3) h1 (Finset.mem_image_of_mem _ hl)
  refine ⟨S.image cl, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (Finset.card_pos.1 (by omega)).image _
  · rintro _ hs _ hs' h1
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hs'
    obtain ⟨s, b, rfl⟩ := hc.conn l l' (hfree l hl) h1
    rw [hc.act _ _ _ (hfree l hl), hz s b l hl hl', add_zero]
  · intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
    exact hfree l hl
  · ext l'
    rw [mem_pre, Finset.mem_image]
    refine ⟨fun h1 => ⟨l', h1, rfl⟩, ?_⟩
    rintro ⟨l, hl, h1⟩
    obtain ⟨s, b, rfl⟩ := hc.conn l l' (hfree l hl) (congrArg Prod.fst h1)
    have h2 : ((s * j' + b * q' : ℤ) : ZMod e) = (0 : ℤ) := by
      have := congrArg Prod.snd h1
      rw [hc.act _ _ _ (hfree l hl)] at this
      simpa using this
    obtain ⟨p', hp', h'⟩ := J.mvk hσ hI hp h hL s b 0 h2
    rw [mul_zero, add_zero] at h'
    rw [J.place hσ hp hp' h h' hL]
    exact Finset.mem_image_of_mem _ hl

omit hσ hI hc in
/-- the face `σ` has the side from `x` on, with `L` edges and the classes `C` -/
def Sc (Sh : U → ℤ → ℕ → Finset Tok → Prop) (cl : Tok → Fin (t + 1) × ZMod e) (σ : Finset U) (x : ℤ) (L : ℕ) (C : Finset (Fin (t + 1) × ZMod e)) : Prop :=
  Gd t e C ∧ L ≤ M ∧ ∃ p ∈ σ, Sh p x L (pre cl C)

theorem CutModel.sc_shift {x : ℤ} {L : ℕ} {C : Finset (Fin (t + 1) × ZMod e)} (h : Sc (M := M) Sh cl σ x L C) (k : ℤ) : Sc (M := M) Sh cl σ (x + M * k) L (addp C (k : ZMod e)) := by
  obtain ⟨h1, h2, p, h3, h4⟩ := h
  obtain ⟨s, b, h5, _⟩ := J.sb' k
  obtain ⟨p', h6, h7⟩ := J.mvk hσ hI h3 h4 (J.half h2) s b k h5
  rw [hc.pre_image h1 J.comm, h5] at h7
  exact ⟨gd_addp h1 _, h2, p', h6, h7⟩

omit hσ hI in
theorem CutModel.sc_len {x : ℤ} {L : ℕ} {C : Finset (Fin (t + 1) × ZMod e)} (h : Sc (M := M) Sh cl σ x L C) : L = 1 + wt a e C ∧ 2 ≤ L := by
  obtain ⟨h1, _, p, _, h4⟩ := h
  have := J.card h4
  rw [hc.wt_pre h1] at this; omega

omit hI in
/-- two sides of one face -/
theorem CutModel.sc_pair {x x' : ℤ} {L L' : ℕ} {C C' : Finset (Fin (t + 1) × ZMod e)} (h : Sc (M := M) Sh cl σ x L C) (h' : Sc (M := M) Sh cl σ x' L' C') (hx : x ≤ x') :
    (x' + L' ≤ x + L ∧ C' ⊆ C) ∨ (x' = x ∧ x + L ≤ x' + L' ∧ C ⊆ C') ∨ (x + L ≤ x' ∧ (x' + L' ≤ x + N → Disjoint C C')) := by
  obtain ⟨h1, h2, p, h3, h4⟩ := h
  obtain ⟨h1', h2', p', h3', h4'⟩ := h'
  rcases J.pair hσ h3 h3' h4 h4' (J.half h2) (J.half h2') hx with h5 | h5 | h5
  · exact .inl ⟨h5.1, hc.pre_sub h1' h5.2⟩
  · exact .inr (.inl ⟨h5.1, h5.2.1, hc.pre_sub h1 h5.2.2⟩)
  · exact .inr (.inr ⟨h5.1, fun h6 => hc.pre_disj h1 (h5.2 h6)⟩)

omit J hσ hI hc in
theorem ix_disj (he : 2 ≤ e) {C C' : Finset (Fin (t + 1) × ZMod e)} (m : ℤ) (h : ∀ k : ℤ, m ≤ k → k < m + e → Disjoint C (addp C' (k : ZMod e))) : Disjoint (ix e C) (ix e C') := by
  have : NeZero e := ⟨by omega⟩
  rw [Finset.disjoint_left]
  intro i h1 h2
  obtain ⟨⟨_, p⟩, h3, rfl⟩ := mem_ix.1 h1
  obtain ⟨⟨_, p'⟩, h4, h5⟩ := mem_ix.1 h2
  simp only at h5; subst h5
  have e0 := Int.emod_nonneg ((p - p').val - m : ℤ) (show (e : ℤ) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos ((p - p').val - m : ℤ) (show (0 : ℤ) < e by omega)
  have h6 : ((m + ((p - p').val - m : ℤ) % (e : ℤ) : ℤ) : ZMod e) = p - p' := by
    push_cast; simp
  refine Finset.disjoint_left.1 (h (m + ((p - p').val - m : ℤ) % (e : ℤ)) (by omega) (by omega)) h3 (mem_addp.2 ?_)
  rw [h6]; simpa using h4

variable (hsz : size a (Finset.univ : Finset (Fin (t + 1))) = M) (hpos : ∀ i, 1 ≤ a i)
include hsz hpos

omit J hσ hI hc hsz hpos in
/-- `c` is a datum of the face -/
def Dt (a : Fin (t + 1) → ℕ) (Sh : U → ℤ → ℕ → Finset Tok → Prop) (M : ℕ) (cl : Tok → Fin (t + 1) × ZMod e) (σ : Finset U) (c : Arc (Fin (t + 1) × ZMod e)) : Prop :=
  Valid a e Finset.univ c ∧ Ok t e c ∧ Sc (M := M) Sh cl σ (st M c) (ln M c) (cs c)

/-- **two data of one invariant face fit** -/
theorem CutModel.fit {c c' : Arc (Fin (t + 1) × ZMod e)} (h : Dt a Sh M cl σ c) (h' : Dt a Sh M cl σ c') : Fit a e c c' := by
  have hM := J.hM; have he := J.he; have hN := J.nz
  have mul_le : ∀ {k k' : ℤ}, k ≤ k' → (M : ℤ) * k ≤ M * k' := fun h => mul_le_mul_of_nonneg_left h (by omega)
  have cc : ∀ {lo hi C lo' hi' C'}, Dt a Sh M cl σ (.cut lo hi C) → Dt a Sh M cl σ (.cut lo' hi' C') → lo ≤ lo' → Fit a e (.cut lo hi C) (.cut lo' hi' C') := by
    intro lo hi C lo' hi' C' ⟨v, o, s⟩ ⟨v', o', s'⟩ hle
    have b := cut_num hsz v o hpos; have b' := cut_num hsz v' o' hpos
    simp only [Valid, hsz] at v v'
    simp only [st, ln, cs] at b b' s s'
    simp only [Fit]
    rcases J.sc_pair hσ hc s s' (by omega) with h1 | h1 | h1
    · exact .inl ⟨hle, by omega, h1.2⟩
    · exact .inr (.inl ⟨by omega, by omega, h1.2.2⟩)
    · refine .inr (.inr ⟨.inl (by omega), ix_disj he 0 fun k k0 k1 => ?_⟩)
      have m1 := mul_le k0
      have m2 := mul_le (show k ≤ e - 1 by omega)
      have m3 : (M : ℤ) * (e - 1) = N - M := by rw [hN]; ring
      rcases J.sc_pair hσ hc s (J.sc_shift hσ hI hc s' k) (by omega) with h2 | h2 | h2
      · omega
      · omega
      · exact h2.2 (by omega)
  have co : ∀ {lo hi C lo' hi' C'}, Dt a Sh M cl σ (.cut lo hi C) → Dt a Sh M cl σ (.over lo' hi' C') → Fit a e (.cut lo hi C) (.over lo' hi' C') := by
    intro lo hi C lo' hi' C' ⟨v, o, s⟩ ⟨v', o', s'⟩
    have b := cut_num hsz v o hpos; have b' := cut_num hsz v' o' hpos
    simp only [Valid, hsz] at v v'
    simp only [st, ln, cs] at b b' s s'
    simp only [Fit]
    rcases J.sc_pair hσ hc s' s (by omega) with h1 | h1 | h1
    · exact .inl ⟨by omega, h1.2⟩
    · omega
    · have s1 := J.sc_shift hσ hI hc s' 1
      rw [mul_one] at s1
      rcases le_or_gt hi' lo with h2 | h2
      · rcases J.sc_pair hσ hc s1 s (by omega) with h3 | h3 | h3
        · refine .inr (.inl ⟨h2, ?_⟩)
          rw [addp_bk]
          have := addp_mono h3.2 (-1)
          rwa [addp_add, Int.cast_one, add_neg_cancel, addp_zero] at this
        · omega
        · omega
      · rcases J.sc_pair hσ hc s s1 (by omega) with h3 | h3 | h3
        · omega
        · omega
        · refine .inr (.inr ⟨by omega, by omega, ix_disj he 1 fun k k0 k1 => ?_⟩)
          have m1 := mul_le k0
          have m2 := mul_le (show k ≤ e by omega)
          rcases J.sc_pair hσ hc s (J.sc_shift hσ hI hc s' k) (by omega) with h4 | h4 | h4
          · omega
          · omega
          · exact h4.2 (by omega)
  have oo : ∀ {lo hi C lo' hi' C'}, Dt a Sh M cl σ (.over lo hi C) → Dt a Sh M cl σ (.over lo' hi' C') → hi ≤ hi' → Fit a e (.over lo hi C) (.over lo' hi' C') := by
    intro lo hi C lo' hi' C' ⟨v, o, s⟩ ⟨v', o', s'⟩ hle
    simp only [Valid, hsz] at v v'
    simp only [st, ln, cs] at s s'
    simp only [Fit]
    rcases J.sc_pair hσ hc s s' (by omega) with h1 | h1 | h1
    · exact .inr ⟨by omega, hle, h1.2⟩
    · exact .inl ⟨by omega, by omega, h1.2.2⟩
    · omega
  cases c with
  | ray => exact h.2.1.elim
  | cut lo hi C =>
    cases c' with
    | ray => exact h'.2.1.elim
    | cut lo' hi' C' =>
      rcases le_total lo lo' with h1 | h1
      · exact cc h h' h1
      · exact fit_symm (cc h' h h1)
    | «over» lo' hi' C' => exact co h h'
  | «over» lo hi C =>
    cases c' with
    | ray => exact h'.2.1.elim
    | cut lo' hi' C' => exact fit_symm (co h' h)
    | «over» lo' hi' C' =>
      rcases le_total hi hi' with h1 | h1
      · exact oo h h' h1
      · exact fit_symm (oo h' h h1)

end Inv
end L85Row

namespace L85Row

open L85Punct L85Flag HXL85FLAG

variable {U Tok : Type} [DecidableEq U] [Fintype Tok] [DecidableEq Tok] {Y : Finset (Finset U)} {Inv : Finset U → Prop} {N M e : ℕ} {j' q' : ℤ}
  {u ν : Equiv.Perm Tok} {Sh : U → ℤ → ℕ → Finset Tok → Prop}

/-- the invariant faces of `Y` are the unions of the atoms `Ψ c` over the faces of the weighted interval complex -/
structure Pack {t e : ℕ} (a : Fin (t + 1) → ℕ) (Y : Finset (Finset U)) (Inv : Finset U → Prop) (Ψ : Arc (Fin (t + 1) × ZMod e) → Finset U) : Prop where
  ne : ∀ c, Valid a e Finset.univ c → Ok t e c → (Ψ c).Nonempty
  min : ∀ c, Valid a e Finset.univ c → Ok t e c → ∀ s ⊆ Ψ c, s.Nonempty → Inv s → s = Ψ c
  inj : ∀ c, Valid a e Finset.univ c → Ok t e c → ∀ c', Valid a e Finset.univ c' → Ok t e c' → Ψ c = Ψ c' → c = c'
  face : ∀ H, InY a e H → H.biUnion Ψ ∈ Y ∧ Inv (H.biUnion Ψ)
  all : ∀ σ ∈ Y, Inv σ → ∃ H, InY a e H ∧ σ = H.biUnion Ψ

variable (J : CutModel Y Inv N M e j' q' u ν Sh) {t : ℕ} {a : Fin (t + 1) → ℕ} {cl : Tok → Fin (t + 1) × ZMod e} (hc : Cls e j' q' u ν t a cl)
  (hsz : size a (Finset.univ : Finset (Fin (t + 1))) = M) (hpos : ∀ i, 1 ≤ a i)
include J hc hsz hpos

omit hsz hpos in
theorem CutModel.sh_ex {L : ℕ} {C : Finset (Fin (t + 1) × ZMod e)} (h : Gd t e C) (hL : L = 1 + wt a e C) (hL2 : 2 ≤ L) (hLM : L ≤ M) (x : ℤ) : ∃ p, Sh p x L (pre cl C) :=
  J.ex x L _ hL2 hLM (by rw [hc.wt_pre h]; omega) (hc.adm h J.comm)

/-- the vertices of a set of data -/
def Vx (Sh : U → ℤ → ℕ → Finset Tok → Prop) (M : ℕ) (cl : Tok → Fin (t + 1) × ZMod e) (H : Finset (Arc (Fin (t + 1) × ZMod e))) (p : U) : Prop :=
  ∃ c ∈ H, ∃ k : ℤ, Sh p (st M c + M * k) (ln M c) (pre cl (addp (cs c) (k : ZMod e)))

/-- each short side of such a vertex has this form -/
theorem CutModel.vx_side {H : Finset (Arc (Fin (t + 1) × ZMod e))} (hv : ∀ c ∈ H, Valid a e Finset.univ c ∧ Ok t e c) {p : U} (h : Vx Sh M cl H p) {x : ℤ} {L : ℕ} {S : Finset Tok}
    (hs : Sh p x L S) (hL : 2 * L ≤ N) : ∃ c ∈ H, ∃ k : ℤ, x = st M c + M * k ∧ L = ln M c ∧ S = pre cl (addp (cs c) (k : ZMod e)) := by
  obtain ⟨c, hcH, k, h1⟩ := h
  have b := cut_num hsz (hv c hcH).1 (hv c hcH).2 hpos
  have g := gd_addp b.2.2.2.2.2.1 (k : ZMod e)
  obtain ⟨h2, s, i, h3, h4⟩ := J.pos h1 hs b.2.2.2.2.1 hL (hc.adm g J.comm)
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 h3
  refine ⟨c, hcH, k + (s * j' + i * q') - e * m, by rw [J.nz] at hm; linear_combination -hm, h2, ?_⟩
  rw [h4, hc.pre_image g J.comm, addp_add]
  congr 2; push_cast; simp

/-- **data that fit give a face** -/
theorem CutModel.vx_face {H : Finset (Arc (Fin (t + 1) × ZMod e))} (hH : InY a e H) {σ : Finset U} (hσ : ∀ p, p ∈ σ ↔ Vx Sh M cl H p) : σ ∈ Y := by
  have hN := J.nz
  refine J.face σ (fun p hp => ?_) (fun p hp p' hp' x L S x' L' S' h h' hL hL' hx => ?_)
  · obtain ⟨c, hcH, k, h1⟩ := (hσ p).1 hp
    have b := cut_num hsz (hH.1 c hcH).1 (hH.1 c hcH).2 hpos
    exact ⟨_, _, _, h1, J.half b.2.2.2.2.1⟩
  · obtain ⟨c, hcH, k, rfl, rfl, rfl⟩ := J.vx_side hc hsz hpos hH.1 ((hσ p).1 hp) h hL
    obtain ⟨c', hcH', k', rfl, rfl, rfl⟩ := J.vx_side hc hsz hpos hH.1 ((hσ p').1 hp') h' hL'
    have b := cut_num hsz (hH.1 c hcH).1 (hH.1 c hcH).2 hpos
    have b' := cut_num hsz (hH.1 c' hcH').1 (hH.1 c' hcH').2 hpos
    obtain ⟨r1, r2⟩ := rl hsz J.hM hpos (hH.1 c hcH).2 (hH.1 c' hcH').2 (hH.1 c hcH).1 (hH.1 c' hcH').1 (hH.2 c hcH c' hcH')
    have ek : (M : ℤ) * (k' - k) = M * k' - M * k := by ring
    have ph : addp (addp (cs c') ((k' - k : ℤ) : ZMod e)) (k : ZMod e) = addp (cs c') (k' : ZMod e) := by rw [addp_add]; congr 1; push_cast; ring
    rcases r1 (k' - k) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h1
    · refine .inl ⟨by omega, pre_mono ?_⟩
      have := addp_mono h3 (k : ZMod e)
      rwa [ph] at this
    · refine .inr (.inl ⟨by omega, by omega, pre_mono ?_⟩)
      have := addp_mono h3 (k : ZMod e)
      rwa [ph] at this
    · have h2 : st M c + ln M c ≤ st M c' + M * (k' - k) := by rcases h1 with h1 | h1 <;> omega
      refine .inr (.inr ⟨by omega, fun h4 => pre_dis ?_⟩)
      by_contra h5
      have h6 : ¬ Disjoint (cs c) (addp (cs c') ((k' - k : ℤ) : ZMod e)) := by
        intro h6; apply h5
        rw [← ph]
        rw [Finset.disjoint_left] at h6 ⊢
        intro s q1 q2
        exact h6 (mem_addp.1 q1) (mem_addp.1 q2)
      obtain ⟨k0, h7, h8⟩ := r2 _ h6
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h7
      have h9 : (M : ℤ) * k0 = M * (k' - k) - N * m := by rw [hN]; linear_combination -(M : ℤ) * hm
      have hNp : (0 : ℤ) ≤ N := by omega
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · have q : (N : ℤ) * m ≤ N * (-1) := mul_le_mul_of_nonneg_left (by omega) hNp
        rcases h8 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;> omega
      · rw [hm0, mul_zero] at h9
        rcases h8 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;> omega
      · have q : (N : ℤ) * 1 ≤ N * m := mul_le_mul_of_nonneg_left (by omega) hNp
        rcases h8 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;> omega

open Classical in
omit J hc hsz hpos in
/-- all its shifts -/
noncomputable def Psi (Sh : U → ℤ → ℕ → Finset Tok → Prop) (M : ℕ) (cl : Tok → Fin (t + 1) × ZMod e) (c : Arc (Fin (t + 1) × ZMod e)) : Finset U :=
  if hU : Nonempty U then (Finset.range e).image fun k : ℕ => if h : ∃ p, Sh p (st M c + M * (k : ℤ)) (ln M c) (pre cl (addp (cs c) ((k : ℤ) : ZMod e))) then h.choose else hU.some else ∅

theorem CutModel.mem_Psi {c : Arc (Fin (t + 1) × ZMod e)} (hv : Valid a e Finset.univ c) (ho : Ok t e c) {p : U} :
    p ∈ Psi Sh M cl c ↔ ∃ k : ℤ, Sh p (st M c + M * k) (ln M c) (pre cl (addp (cs c) (k : ZMod e))) := by
  have he := J.he
  have b := cut_num hsz hv ho hpos
  have ex : ∀ k : ℤ, ∃ p, Sh p (st M c + M * k) (ln M c) (pre cl (addp (cs c) (k : ZMod e))) := fun k =>
    J.sh_ex hc (gd_addp b.2.2.2.2.2.1 _) (by rw [wt_addp b.2.2.2.2.2.1.2.1]; exact b.2.2.1) b.2.2.2.1 b.2.2.2.2.1 _
  have hU : Nonempty U := ⟨(ex 0).choose⟩
  unfold Psi
  rw [dite_eq_left hU, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    rw [dite_eq_left (ex k)]; exact ⟨k, (ex k).choose_spec⟩
  · rintro ⟨k, hk⟩
    have e0 := Int.emod_nonneg k (show (e : ℤ) ≠ 0 by omega)
    have e1 := Int.emod_lt_of_pos k (show (0 : ℤ) < e by omega)
    have e2 := Int.emod_add_mul_ediv k (e : ℤ)
    have e3 : (((k % (e : ℤ)).toNat : ℕ) : ℤ) = k % (e : ℤ) := Int.toNat_of_nonneg e0
    refine ⟨(k % (e : ℤ)).toNat, Finset.mem_range.2 (by omega), ?_⟩
    rw [dite_eq_left (ex _)]
    refine J.uniq (ex _).choose_spec ?_
    have h1 : (((((k % (e : ℤ)).toNat : ℕ) : ℤ)) : ZMod e) = k := by rw [e3]; simp
    rw [h1]
    refine J.per hk (Int.modEq_iff_dvd.2 ⟨k / (e : ℤ), ?_⟩)
    rw [e3, J.nz]; linear_combination -(M : ℤ) * e2

theorem CutModel.mem_union {H : Finset (Arc (Fin (t + 1) × ZMod e))} (hv : ∀ c ∈ H, Valid a e Finset.univ c ∧ Ok t e c) (p : U) : p ∈ H.biUnion (Psi Sh M cl) ↔ Vx Sh M cl H p := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, h, h1⟩; exact ⟨c, h, (J.mem_Psi hc hsz hpos (hv c h).1 (hv c h).2).1 h1⟩
  · rintro ⟨c, h, h1⟩; exact ⟨c, h, (J.mem_Psi hc hsz hpos (hv c h).1 (hv c h).2).2 h1⟩

omit J hc hsz hpos in
theorem fit_refl {c : Arc (Fin (t + 1) × ZMod e)} (ho : Ok t e c) : Fit a e c c := by
  cases c with
  | ray => exact ho.elim
  | cut lo hi C => exact .inl ⟨le_rfl, le_rfl, Finset.Subset.rfl⟩
  | «over» lo hi C => exact .inl ⟨le_rfl, le_rfl, Finset.Subset.rfl⟩

theorem CutModel.pack : Pack a Y Inv (Psi Sh M cl) := by
  classical
  have he := J.he
  have hM := J.hM
  have ex : ∀ c, Valid a e Finset.univ c → Ok t e c → ∀ k : ℤ, ∃ p, Sh p (st M c + M * k) (ln M c) (pre cl (addp (cs c) (k : ZMod e))) := fun c hv ho k => by
    have b := cut_num hsz hv ho hpos
    exact J.sh_ex hc (gd_addp b.2.2.2.2.2.1 _) (by rw [wt_addp b.2.2.2.2.2.1.2.1]; exact b.2.2.1) b.2.2.2.1 b.2.2.2.2.1 _
  have mem := fun c hv ho p => J.mem_Psi (c := c) hc hsz hpos hv ho (p := p)
  -- one datum
  have one : ∀ c, Valid a e Finset.univ c → Ok t e c → InY a e {c} := fun c hv ho =>
    ⟨by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨hv, ho⟩, by simp only [Finset.mem_singleton]; rintro _ rfl _ rfl; exact fit_refl ho⟩
  have fc : ∀ H, InY a e H → H.biUnion (Psi Sh M cl) ∈ Y := fun H hH => J.vx_face hc hsz hpos hH (J.mem_union hc hsz hpos hH.1)
  -- moving a vertex of an atom
  have mvA : ∀ c, Valid a e Finset.univ c → Ok t e c → ∀ (k k' : ℤ), ∃ s b, ((s * j' + b * q' : ℤ) : ZMod e) = (k' - k : ℤ) ∧
      ∀ p', Sh p' (st M c + M * k + M * (s * j' + b * q')) (ln M c) ((pre cl (addp (cs c) (k : ZMod e))).image (GA u ν s b)) →
        Sh p' (st M c + M * k') (ln M c) (pre cl (addp (cs c) (k' : ZMod e))) := by
    intro c hv ho k k'
    have b := cut_num hsz hv ho hpos
    obtain ⟨s, i, h1, h2⟩ := J.sb' (k' - k)
    refine ⟨s, i, h1, fun p' h3 => ?_⟩
    rw [hc.pre_image (gd_addp b.2.2.2.2.2.1 _) J.comm, addp_add, h1] at h3
    have h4 : (k : ZMod e) + ((k' - k : ℤ) : ZMod e) = k' := by push_cast; ring
    rw [h4] at h3
    refine J.per h3 ((Int.ModEq.trans (h2 _) ?_).symm)
    rw [show st M c + M * k + M * (k' - k) = st M c + M * k' by ring]
  have iv : ∀ H, InY a e H → Inv (H.biUnion (Psi Sh M cl)) := by
    intro H hH
    refine J.mvc (fc H hH) fun p hp => ?_
    obtain ⟨c, hcH, k, h1⟩ := (J.mem_union hc hsz hpos hH.1 p).1 hp
    obtain ⟨hv, ho⟩ := hH.1 c hcH
    have b := cut_num hsz hv ho hpos
    refine ⟨_, _, _, h1, J.half b.2.2.2.2.1, fun s i => ?_⟩
    obtain ⟨p', hp'⟩ := ex c hv ho (k + (s * j' + i * q'))
    refine ⟨p', Finset.mem_biUnion.2 ⟨c, hcH, (mem c hv ho p').2 ⟨_, hp'⟩⟩, ?_⟩
    rw [hc.pre_image (gd_addp b.2.2.2.2.2.1 _) J.comm, addp_add]
    rw [show st M c + M * k + M * (s * j' + i * q') = st M c + M * (k + (s * j' + i * q')) by ring]
    convert hp' using 3; push_cast; ring
  have psiF : ∀ c, Valid a e Finset.univ c → Ok t e c → Psi Sh M cl c ∈ Y ∧ Inv (Psi Sh M cl c) := fun c hv ho => by
    have h1 := fc _ (one c hv ho); have h2 := iv _ (one c hv ho)
    rw [Finset.singleton_biUnion] at h1 h2; exact ⟨h1, h2⟩
  refine ⟨fun c hv ho => ?_, fun c hv ho s hs hne hi => ?_, fun c hv ho c' hv' ho' h => ?_, fun H hH => ⟨fc H hH, iv H hH⟩, fun σ hσ hI => ?_⟩
  · obtain ⟨p, hp⟩ := ex c hv ho 0
    exact ⟨p, (mem c hv ho p).2 ⟨0, hp⟩⟩
  · have b := cut_num hsz hv ho hpos
    refine Finset.Subset.antisymm hs fun p' hp' => ?_
    obtain ⟨p, hp⟩ := hne
    obtain ⟨k, hk⟩ := (mem c hv ho p).1 (hs hp)
    obtain ⟨k', hk'⟩ := (mem c hv ho p').1 hp'
    obtain ⟨s1, i, _, h2⟩ := mvA c hv ho k k'
    obtain ⟨p1, hp1, h3⟩ := J.mv (J.down _ (psiF c hv ho).1 s hs) hi hp hk (J.half b.2.2.2.2.1) s1 i
    rw [J.uniq hk' (h2 _ h3)]; exact hp1
  · have b := cut_num hsz hv ho hpos; have b' := cut_num hsz hv' ho' hpos
    obtain ⟨p, hp⟩ := ex c' hv' ho' 0
    obtain ⟨c1, h1, K, h2, h3, h4⟩ := J.vx_side (H := {c}) hc hsz hpos (one c hv ho).1 ⟨c, Finset.mem_singleton_self c, (mem c hv ho p).1 (h ▸ (mem c' hv' ho' p).2 ⟨0, hp⟩)⟩ hp (J.half b'.2.2.2.2.1)
    rw [Finset.mem_singleton] at h1; subst h1
    rw [mul_zero, add_zero] at h2
    rw [Int.cast_zero, addp_zero] at h4
    exact datum_uniq hsz hM hpos hv ho hv' ho' h2 h3
      (Finset.Subset.antisymm (hc.pre_sub b'.2.2.2.2.2.1 h4.le) (hc.pre_sub (gd_addp b.2.2.2.2.2.1 _) h4.ge))
  · obtain ⟨⟨K, hK⟩, _⟩ := interval a e hpos he
    let H : Finset (Arc (Fin (t + 1) × ZMod e)) := (K.biUnion id).filter fun c => Dt a Sh M cl σ c
    have mH : ∀ c, c ∈ H ↔ Dt a Sh M cl σ c := by
      intro c
      simp only [H, Finset.mem_filter, Finset.mem_biUnion, id]
      exact ⟨fun h => h.2, fun h => ⟨⟨{c}, (hK _).2 (one c h.1 h.2.1), Finset.mem_singleton_self c⟩, h⟩⟩
    have hH : InY a e H := ⟨fun c h => ⟨((mH c).1 h).1, ((mH c).1 h).2.1⟩, fun c h c' h' => J.fit hσ hI hc hsz hpos ((mH c).1 h) ((mH c').1 h')⟩
    refine ⟨H, hH, ?_⟩
    ext p
    rw [J.mem_union hc hsz hpos hH.1]
    constructor
    · intro hp
      obtain ⟨x, L, S, h1, h2⟩ := J.short hσ hI p hp
      obtain ⟨C, h3, rfl⟩ := J.good hσ hI hc hp h1 h2
      have h4 := J.lenM hσ hI hp h1 h2
      have h5 : Sc (M := M) Sh cl σ x L C := ⟨h3, h4, p, hp, h1⟩
      obtain ⟨c, k, hv, ho, rfl, rfl, rfl⟩ := datum (x := x) hsz hM (J.sc_len hc h5).1 h4 h3
      refine ⟨c, (mH c).2 ⟨hv, ho, ?_⟩, k, h1⟩
      have := J.sc_shift hσ hI hc h5 (-k)
      rw [addp_add, show st M c + M * k + M * -k = st M c by ring, Int.cast_neg, add_neg_cancel, addp_zero] at this
      exact this
    · rintro ⟨c, h, k, h1⟩
      obtain ⟨_, _, p', hp', h2⟩ := J.sc_shift hσ hI hc ((mH c).1 h).2.2 k
      rw [J.uniq h1 h2]; exact hp'

end L85Row

namespace L85Row

open L85Punct L85Flag HXL85FLAG

attribute [local instance] F16.AtomOf.linearOrder

section Orb
variable {U : Type} [LinearOrder U] {t e : ℕ} {a : Fin (t + 1) → ℕ} {Y : Finset (Finset U)} {T : U → U} {Ψ : Arc (Fin (t + 1) × ZMod e) → Finset U}

/-- If the invariant faces are the unions of atoms over the weighted interval complex, then the orbit complex is pure and shellable, Cohen-Macaulay over
`ℤ`, of dimension `t - 1`. -/
theorem Pack.shell (P : Pack a Y (fun s => s.image T = s) Ψ) (hpos : ∀ i, 1 ≤ a i) (he : 2 ≤ e) :
    SHL.Shellable (F16.orbitC Y T) ∧ F1.IsCM (F16.orbitC Y T) ∧ F1.dim (F16.orbitC Y T) = (t : ℤ) - 1 := by
  classical
  let _ : LinearOrder (Arc (Fin (t + 1) × ZMod e)) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨⟨K, hK⟩, h2⟩ := interval a e hpos he
  obtain ⟨k1, k2, k3⟩ := h2 K hK
  let Θ : Arc (Fin (t + 1) × ZMod e) → F16.AtomOf U := fun c => ⟨Ψ c⟩
  have one : ∀ c, Valid a e Finset.univ c → Ok t e c → InY a e {c} := fun c hv ho =>
    ⟨by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨hv, ho⟩, by simp only [Finset.mem_singleton]; rintro _ rfl _ rfl; exact fit_refl ho⟩
  have psiF : ∀ c, Valid a e Finset.univ c → Ok t e c → Ψ c ∈ Y ∧ (Ψ c).image T = Ψ c := fun c hv ho => by
    have h1 := P.face _ (one c hv ho)
    rwa [Finset.singleton_biUnion] at h1
  have hat : ∀ s, s ∈ F16.atoms Y T ↔ ∃ c, (Valid a e Finset.univ c ∧ Ok t e c) ∧ Ψ c = s := by
    intro s
    rw [F16.OrbitApi.mem_atoms_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨H, hH, rfl⟩ := P.all s h1 h3
      obtain ⟨p, hp⟩ := h2
      obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨hv, ho⟩ := hH.1 c hc
      exact ⟨c, ⟨hv, ho⟩, h4 _ (psiF c hv ho).1 (Finset.subset_biUnion_of_mem Ψ hc) (P.ne c hv ho) (psiF c hv ho).2⟩
    · rintro ⟨c, ⟨hv, ho⟩, rfl⟩
      exact ⟨(psiF c hv ho).1, P.ne c hv ho, (psiF c hv ho).2, fun s _ h2 h3 h4 => P.min c hv ho s h2 h3 h4⟩
  have hun : ∀ H : Finset (Arc (Fin (t + 1) × ZMod e)), (H.image Θ).biUnion F16.AtomOf.val = H.biUnion Ψ := fun H => by rw [Finset.image_biUnion]
  have him : F16.orbitC Y T = K.image (Finset.image Θ) := by
    ext A
    rw [F16.OrbitApi.mem_orbitC_iff, Finset.mem_image]
    constructor
    · rintro ⟨hA, hU⟩
      have hsub : A ⊆ (K.biUnion id).image Θ := by
        intro B hB
        obtain ⟨c, ⟨hv, ho⟩, h1⟩ := (hat _).1 (HXL85CYC.mem_atomsA.1 (hA hB))
        refine Finset.mem_image.2 ⟨c, Finset.mem_biUnion.2 ⟨{c}, (hK _).2 (one c hv ho), Finset.mem_singleton_self c⟩, ?_⟩
        cases B; exact congrArg F16.AtomOf.mk h1
      obtain ⟨H, hH, rfl⟩ := Finset.subset_image_iff.1 hsub
      have hv : ∀ c ∈ H, Valid a e Finset.univ c ∧ Ok t e c := by
        intro c hc
        obtain ⟨s, hs, hcs⟩ := Finset.mem_biUnion.1 (hH hc)
        exact ((hK s).1 hs).1 c hcs
      rw [hun] at hU
      have hinv : (H.biUnion Ψ).image T = H.biUnion Ψ := by
        rw [Finset.biUnion_image]
        exact Finset.biUnion_congr rfl fun c hc => (psiF c (hv c hc).1 (hv c hc).2).2
      obtain ⟨H', hH', h3⟩ := P.all _ hU hinv
      refine ⟨H, (hK _).2 ⟨hv, fun c hc c' hc' => ?_⟩, rfl⟩
      -- each datum of `H` is a datum of `H'`
      have hsubH : ∀ c ∈ H, c ∈ H' := by
        intro c hc
        obtain ⟨p, hp⟩ := P.ne c (hv c hc).1 (hv c hc).2
        have hp' : p ∈ H'.biUnion Ψ := h3 ▸ Finset.mem_biUnion.2 ⟨c, hc, hp⟩
        obtain ⟨c1, h4, h5⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨v1, o1⟩ := hH'.1 c1 h4
        have p0 := psiF c (hv c hc).1 (hv c hc).2
        have p1 := psiF c1 v1 o1
        have hTi : Set.InjOn T (H.biUnion Ψ : Set U) := F16.OrbitApi.injOn_of_image_eq hinv
        have hi : (Ψ c ∩ Ψ c1).image T = Ψ c ∩ Ψ c1 := by
          have s0 : Ψ c ⊆ H.biUnion Ψ := Finset.subset_biUnion_of_mem Ψ hc
          have s1 : Ψ c1 ⊆ H.biUnion Ψ := h3 ▸ Finset.subset_biUnion_of_mem Ψ h4
          rw [Finset.image_inter_of_injOn _ _ (hTi.mono (by intro x hx; rcases hx with hx | hx; exacts [s0 hx, s1 hx])), p0.2, p1.2]
        have hne : (Ψ c ∩ Ψ c1).Nonempty := ⟨p, Finset.mem_inter.2 ⟨hp, h5⟩⟩
        have e1 := P.min c (hv c hc).1 (hv c hc).2 _ Finset.inter_subset_left hne hi
        have e2 := P.min c1 v1 o1 _ Finset.inter_subset_right hne hi
        rw [P.inj c (hv c hc).1 (hv c hc).2 c1 v1 o1 (e1.symm.trans e2)]; exact h4
      exact hH'.2 c (hsubH c hc) c' (hsubH c' hc')
    · rintro ⟨H, hH, rfl⟩
      have h1 := (hK H).1 hH
      refine ⟨fun B hB => ?_, by rw [hun]; exact (P.face H h1).1⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hB
      exact HXL85CYC.mem_atomsA.2 ((hat _).2 ⟨c, h1.1 c hc, rfl⟩)
  have hsh := HXREDJAux.shellable_image Θ K (by
    intro c hc c' hc' h
    obtain ⟨s, hs, h3⟩ : ∃ s ∈ K, c ∈ s := by simpa using hc
    obtain ⟨s', hs', h3'⟩ : ∃ s ∈ K, c' ∈ s := by simpa using hc'
    have v := ((hK s).1 hs).1 c h3
    have v' := ((hK s').1 hs').1 c' h3'
    exact P.inj c v.1 v.2 c' v'.1 v'.2 (F16.AtomOf.mk.inj h)) k1
  rw [him]
  exact ⟨hsh.1, HXSHCMAux.shellable_cm _ _ hsh.1, by rw [hsh.2, k3]⟩

end Orb

/-- `Λ` sends each vertex of `Y'` to a nonempty set of vertices of `Y`; the faces of `Y'` are the sets whose image is a face of `Y`, and each invariant face of `Y`
is such an image. Then the description of the invariant faces of `Y` gives one of the invariant faces of `Y'`. -/
theorem Pack.transfer {U U' : Type} [DecidableEq U] [DecidableEq U'] {t e : ℕ} {a : Fin (t + 1) → ℕ} {Y : Finset (Finset U)} {Inv : Finset U → Prop} {Y' : Finset (Finset U')} {Inv' : Finset U' → Prop}
    {Ψ : Arc (Fin (t + 1) × ZMod e) → Finset U} (P : Pack a Y Inv Ψ) (Λ : U' → Finset U)
    (hne : ∀ s ∈ Y', ∀ v ∈ s, (Λ v).Nonempty) (hdis : ∀ s ∈ Y', ∀ v ∈ s, ∀ s' ∈ Y', ∀ v' ∈ s', ∀ p ∈ Λ v, p ∈ Λ v' → v = v')
    (hdown : ∀ s ∈ Y', ∀ s' ⊆ s, s' ∈ Y') (hface : ∀ s ∈ Y', s.biUnion Λ ∈ Y) (hinv : ∀ s ∈ Y', Inv' s ↔ Inv (s.biUnion Λ))
    (hall : ∀ σ ∈ Y, Inv σ → ∃ s ∈ Y', σ = s.biUnion Λ) : ∃ Ψ' : Arc (Fin (t + 1) × ZMod e) → Finset U', Pack a Y' Inv' Ψ' := by
  classical
  have one : ∀ c, Valid a e Finset.univ c → Ok t e c → InY a e {c} := fun c hv ho =>
    ⟨by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨hv, ho⟩, by simp only [Finset.mem_singleton]; rintro _ rfl _ rfl; exact fit_refl ho⟩
  have hsub : ∀ s ∈ Y', ∀ s' ∈ Y', s.biUnion Λ ⊆ s'.biUnion Λ → s ⊆ s' := by
    intro s hs s' hs' h v hv
    obtain ⟨p, hp⟩ := hne s hs v hv
    obtain ⟨v', hv', hp'⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨v, hv, hp⟩))
    rw [hdis s hs v hv s' hs' v' hv' p hp hp']; exact hv'
  have hinj : ∀ s ∈ Y', ∀ s' ∈ Y', s.biUnion Λ = s'.biUnion Λ → s = s' := fun s hs s' hs' h =>
    Finset.Subset.antisymm (hsub s hs s' hs' h.le) (hsub s' hs' s hs h.ge)
  have ex : ∀ H, InY a e H → ∃ s ∈ Y', H.biUnion Ψ = s.biUnion Λ := fun H hH => hall _ (P.face H hH).1 (P.face H hH).2
  let Ψ' : Arc (Fin (t + 1) × ZMod e) → Finset U' := fun c => if h : InY a e {c} then (ex _ h).choose else ∅
  have hΨ : ∀ c, Valid a e Finset.univ c → Ok t e c → Ψ' c ∈ Y' ∧ Ψ c = (Ψ' c).biUnion Λ := by
    intro c hv ho
    have h := one c hv ho
    simp only [Ψ']; rw [dite_eq_left h]
    exact ⟨(ex _ h).choose_spec.1, (Finset.singleton_biUnion.symm).trans (ex _ h).choose_spec.2⟩
  have hU : ∀ H, InY a e H → H.biUnion Ψ' ∈ Y' ∧ (H.biUnion Ψ').biUnion Λ = H.biUnion Ψ := by
    intro H hH
    obtain ⟨s, hs, h1⟩ := ex H hH
    have h2 : H.biUnion Ψ' ⊆ s := by
      intro v hv
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨h3, h4⟩ := hΨ c (hH.1 c hc).1 (hH.1 c hc).2
      exact hsub _ h3 s hs (by rw [← h4, ← h1]; exact Finset.subset_biUnion_of_mem Ψ hc) hvc
    refine ⟨hdown s hs _ h2, ?_⟩
    rw [Finset.biUnion_biUnion]
    exact Finset.biUnion_congr rfl fun c hc => (hΨ c (hH.1 c hc).1 (hH.1 c hc).2).2.symm
  refine ⟨Ψ', ⟨fun c hv ho => ?_, fun c hv ho s hs hn hi => ?_, fun c hv ho c' hv' ho' h => ?_, fun H hH => ⟨(hU H hH).1, ?_⟩, fun σ hσ hi => ?_⟩⟩
  · obtain ⟨p, hp⟩ := P.ne c hv ho
    rw [(hΨ c hv ho).2] at hp
    obtain ⟨v, hv, _⟩ := Finset.mem_biUnion.1 hp
    exact ⟨v, hv⟩
  · obtain ⟨h1, h2⟩ := hΨ c hv ho
    have hs' := hdown _ h1 s hs
    obtain ⟨v, hvs⟩ := hn
    obtain ⟨p, hp⟩ := hne s hs' v hvs
    refine hinj s hs' _ h1 (Eq.trans ?_ h2)
    refine P.min c hv ho _ ?_ ⟨p, Finset.mem_biUnion.2 ⟨v, hvs, hp⟩⟩ ((hinv s hs').1 hi)
    rw [h2]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hs
  · exact P.inj c hv ho c' hv' ho' (by rw [(hΨ c hv ho).2, (hΨ c' hv' ho').2, h])
  · rw [hinv _ (hU H hH).1, (hU H hH).2]; exact (P.face H hH).2
  · obtain ⟨H, hH, h1⟩ := P.all _ (hface σ hσ) ((hinv σ hσ).1 hi)
    exact ⟨H, hH, hinj σ hσ _ (hU H hH).1 (by rw [h1, (hU H hH).2])⟩

end L85Row

/-! ### Type A: the points of `CPF(A_n)` as sets of tokens -/

namespace L85Row.TA

open DICTA F16

variable {n : ℕ}

/-- number of tokens of `S` with a number at most `k` -/
def cnt (S : Finset (Fin (n + 1))) (k : ℕ) : ℕ := (S.filter fun z => z.val ≤ k).card

/-- the centred indicator of a set of tokens, as a vector of the root space -/
noncomputable def pt (S : Finset (Fin (n + 1))) : Fin n →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun k : Fin n => (cnt S k.val : ℝ) - (k.val + 1) * S.card / (n + 1)

theorem cnt_succ (S : Finset (Fin (n + 1))) {z : ℕ} (hz : z + 1 < n + 1) : cnt S (z + 1) = cnt S z + if (⟨z + 1, hz⟩ : Fin (n + 1)) ∈ S then 1 else 0 := by
  unfold cnt
  have : S.filter (fun w => w.val ≤ z + 1) = S.filter (fun w => w.val ≤ z) ∪ S.filter (fun w => w = ⟨z + 1, hz⟩) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge z w.val with h | h
      · exact .inr ⟨h1, by omega⟩
      · exact .inl ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  rw [this, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.filter_eq', ite_eq_left h, Finset.card_singleton]
    · rw [Finset.filter_eq', ite_eq_right h, Finset.card_empty]
  · rw [Finset.disjoint_left]; intro w h1 h2
    have h1 := (Finset.mem_filter.1 h1).2; have h2 := (Finset.mem_filter.1 h2).2
    rw [h2] at h1; simp at h1

theorem cnt_zero (S : Finset (Fin (n + 1))) : cnt S 0 = if (0 : Fin (n + 1)) ∈ S then 1 else 0 := by
  unfold cnt
  have : S.filter (fun w => w.val ≤ 0) = S.filter (fun w => w = 0) := by
    ext w; simp only [Finset.mem_filter, Fin.ext_iff, Fin.val_zero]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [this, Finset.filter_eq']; split_ifs <;> simp

theorem cnt_top (S : Finset (Fin (n + 1))) : cnt S n = S.card := by
  unfold cnt; congr 1; exact Finset.filter_true_of_mem fun w _ => by omega

theorem coords_pt (hn : 0 < n) (S : Finset (Fin (n + 1))) (z : Fin (n + 1)) :
    edgeCoordinates n (pt S) z.val = (if z ∈ S then 1 else 0) - (S.card : ℝ) / (n + 1) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨z, hz⟩ := z
  rw [coords_apply]
  simp only [pt, Finsupp.equivFunOnFinite_symm_apply_apply]
  rcases Nat.eq_zero_or_pos z with rfl | h0
  · rw [dite_eq_left hn, dite_eq_right (by omega), cnt_zero]
    have : (⟨0, hz⟩ : Fin (n + 1)) = 0 := rfl
    rw [this]; push_cast; ring
  · obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have hc := cnt_succ S hz
    rw [dite_eq_left (show 0 < z + 1 ∧ z + 1 ≤ n by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases h1 : z + 1 < n
    · rw [dite_eq_left h1, hc]; push_cast; ring
    · have h2 : z + 1 = n := by omega
      rw [dite_eq_right h1]
      have h3 : cnt S (z + 1) = S.card := by rw [h2, cnt_top]
      rw [hc] at h3
      have h4 : (S.card : ℝ) = cnt S z + if (⟨z + 1, hz⟩ : Fin (n + 1)) ∈ S then 1 else 0 := by exact_mod_cast h3.symm
      have h5 : (z : ℝ) + 1 = n := by exact_mod_cast h2
      rw [h5]
      field_simp
      rw [h4]; ring

theorem coords_far (v : Fin n →₀ ℝ) {z : ℕ} (hz : n < z) : edgeCoordinates n v z = 0 := by
  rw [coords_apply, dite_eq_right (by omega), dite_eq_right (by omega), sub_zero]

theorem vec_ext {v w : Fin n →₀ ℝ} (h : ∀ z : Fin (n + 1), edgeCoordinates n v z.val = edgeCoordinates n w z.val) : v = w := by
  apply edgeCoordinates_injective n
  funext z
  by_cases hz : z < n + 1
  · exact h ⟨z, hz⟩
  · rw [coords_far _ (by omega), coords_far _ (by omega)]

theorem pt_inj (hn : 0 < n) {S S' : Finset (Fin (n + 1))} (hc : S.card = S'.card) (h : pt S = pt S') : S = S' := by
  ext z
  have : edgeCoordinates n (pt S) z.val = edgeCoordinates n (pt S') z.val := by rw [h]
  rw [coords_pt hn, coords_pt hn, hc] at this
  have h1 : (if z ∈ S then (1 : ℝ) else 0) = if z ∈ S' then 1 else 0 := by linarith
  by_cases h2 : z ∈ S <;> by_cases h3 : z ∈ S' <;> simp_all

theorem pt_compl (hn : 0 < n) (S : Finset (Fin (n + 1))) : pt Sᶜ = -pt S := by
  apply vec_ext; intro z
  rw [map_neg, Pi.neg_apply, coords_pt hn, coords_pt hn]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (Sᶜ.card : ℝ) = n + 1 - S.card := by
    have := Finset.card_compl_add_card S
    rw [Fintype.card_fin] at this
    have h2 : (Sᶜ.card : ℝ) + S.card = n + 1 := by exact_mod_cast this
    linarith
  rw [h1]
  by_cases h2 : z ∈ S
  · simp only [h2, Finset.mem_compl, not_true_eq_false, ite_true, ite_false]; field_simp; ring
  · simp only [h2, Finset.mem_compl, not_false_eq_true, ite_true, ite_false]; field_simp; ring

section Action
variable {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)

/-- `w` acts on the coordinates as the permutation `p` -/
def Act (w : W) (p : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ (v : Fin n →₀ ℝ) (z : Fin (n + 1)), edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs w v) (p z).val = edgeCoordinates n v z.val

variable {cs}

theorem act_one : Act cs 1 1 := fun v z => by rw [map_one]; rfl
theorem act_mul {w w' : W} {p p' : Equiv.Perm (Fin (n + 1))} (h : Act cs w p) (h' : Act cs w' p') : Act cs (w * w') (p * p') := fun v z => by
  rw [map_mul, Module.End.mul_apply, Equiv.Perm.mul_apply, h, h']
theorem act_inv {w : W} {p : Equiv.Perm (Fin (n + 1))} (h : Act cs w p) : Act cs w⁻¹ p⁻¹ := fun v z => by
  have := h (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ v) (p⁻¹ z)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at this
  simpa using this.symm
theorem act_pow {w : W} {p : Equiv.Perm (Fin (n + 1))} (h : Act cs w p) (k : ℕ) : Act cs (w ^ k) (p ^ k) := by
  induction k with
  | zero => simpa using act_one
  | succ k ih => rw [pow_succ, pow_succ]; exact act_mul ih h

theorem act_simple (i : Fin n) : Act cs (cs.simple i) (Equiv.swap i.castSucc i.succ) := by
  intro v z
  have key : ∀ y : ℕ, edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) y = edgeCoordinates n v (Equiv.swap i.val (i.val + 1) y) := by
    intro y
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]
    | single j t =>
      have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
      rw [H, map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, coords_simple_reflection, coords_simple]
  rw [key]
  congr 1
  by_cases h1 : z = i.castSucc
  · subst h1; rw [Equiv.swap_apply_left]; simp
  by_cases h2 : z = i.succ
  · subst h2; rw [Equiv.swap_apply_right]; simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
  · intro h; exact h1 (Fin.ext h)
  · intro h; exact h2 (Fin.ext h)

theorem act_ex (w : W) : ∃ p, Act cs w p := by
  refine cs.simple_induction (p := fun w => ∃ p, Act cs w p) w (fun i => ⟨_, act_simple i⟩) ⟨1, act_one⟩ (fun w w' h h' => ?_)
  obtain ⟨p, hp⟩ := h; obtain ⟨p', hp'⟩ := h'; exact ⟨_, act_mul hp hp'⟩

theorem act_surj (p : Equiv.Perm (Fin (n + 1))) : ∃ w, Act cs w p := by
  have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hp using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨_, act_simple i⟩
  | one => exact ⟨1, act_one⟩
  | mul x y _ _ hx hy => obtain ⟨w, hw⟩ := hx; obtain ⟨w', hw'⟩ := hy; exact ⟨_, act_mul hw hw'⟩

theorem act_pt (hn : 0 < n) {w : W} {p : Equiv.Perm (Fin (n + 1))} (h : Act cs w p) (S : Finset (Fin (n + 1))) :
    F16.CoxeterSystem.geometricRepresentation cs w (pt S) = pt (S.image p) := by
  apply vec_ext; intro z
  have := h (pt S) (p⁻¹ z)
  rw [show p (p⁻¹ z) = z by simp] at this
  rw [this, coords_pt hn, coords_pt hn, Finset.card_image_of_injective _ p.injective]
  congr 2
  rw [eq_iff_iff, Finset.mem_image]
  exact ⟨fun h => ⟨_, h, by simp⟩, fun ⟨y, h1, h2⟩ => by rw [← h2]; simpa using h1⟩

end Action

/-! ### the token cycle of the Coxeter element -/

/-- the token number `m` in the cycle of the Coxeter element -/
def zF (P n : ℕ) (m : ℤ) : Fin (n + 1) := ⟨zeta P n m, Nat.lt_succ_of_le (zeta_le P n m)⟩

theorem zF_eq {P n : ℕ} {a b : ℤ} : zF P n a = zF P n b ↔ a ≡ b [ZMOD ((n + 1 : ℕ) : ℤ)] := by
  rw [zF, zF, Fin.mk.injEq]
  constructor
  · intro h
    obtain ⟨r, q, h1, h2⟩ := residue n a
    obtain ⟨r', q', h1', h2'⟩ := residue n b
    rw [zeta_of q h1 h2, zeta_of q' h1' h2'] at h
    have : r = r' := by split_ifs at h <;> omega
    subst this
    exact Int.modEq_iff_dvd.2 ⟨q' - q, by rw [h1, h1']; push_cast; ring⟩
  · intro h
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
    obtain ⟨r, q, h1, h2⟩ := residue n a
    rw [zeta_of q h1 h2, zeta_of (q + k) (by push_cast at hk; linear_combination hk + h1) h2]

/-- each token has a number in each window of `n + 1` numbers -/
theorem zF_surj (P : ℕ) (x : ℤ) (y : Fin (n + 1)) : ∃ k : ℕ, k < n + 1 ∧ zF P n (x + k) = y := by
  have hinj : Function.Injective fun k : Fin (n + 1) => zF P n (x + (k.val : ℤ)) := by
    intro k k' h
    have h1 := zF_eq.1 h
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h1
    have := k.2; have := k'.2
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with h | h | h
      · have : ((n + 1 : ℕ) : ℤ) * c ≤ ((n + 1 : ℕ) : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        push_cast at this hc; omega
      · exact h
      · have : ((n + 1 : ℕ) : ℤ) * 1 ≤ ((n + 1 : ℕ) : ℤ) * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
        push_cast at this hc; omega
    rw [hc0] at hc; apply Fin.ext; omega
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 hinj) y
  exact ⟨k.val, k.2, hk⟩

theorem near {x : ℤ} {n : ℕ} {k k' : ℤ} (h : x + k ≡ x + k' [ZMOD ((n + 1 : ℕ) : ℤ)]) (h1 : k - k' < n + 1) (h2 : k' - k < n + 1) : k = k' := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · have : ((n + 1 : ℕ) : ℤ) * c ≤ ((n + 1 : ℕ) : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      push_cast at this hc; omega
    · exact h
    · have : ((n + 1 : ℕ) : ℤ) * 1 ≤ ((n + 1 : ℕ) : ℤ) * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
      push_cast at this hc; omega
  rw [hc0] at hc; omega

/-- `l` successive tokens from the number `x` on -/
def run (P n : ℕ) (x : ℤ) (l : ℕ) : Finset (Fin (n + 1)) := (Finset.range l).image fun k : ℕ => zF P n (x + (k : ℤ))

theorem mem_run {P : ℕ} {x : ℤ} {l : ℕ} {y : Fin (n + 1)} : y ∈ run P n x l ↔ ∃ m : ℤ, x ≤ m ∧ m < x + l ∧ zF P n m = y := by
  unfold run
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩; have := Finset.mem_range.1 hk; exact ⟨x + k, by omega, by omega, rfl⟩
  · rintro ⟨m, h1, h2, rfl⟩; exact ⟨(m - x).toNat, Finset.mem_range.2 (by omega), by congr 1; omega⟩

/-- in a window: the token number `m` lies in the run exactly if `m` does -/
theorem mem_run_iff {P : ℕ} {x : ℤ} {l : ℕ} {m : ℤ} (h1 : m < x + n + 1) (h2 : x + l ≤ m + n + 1) : zF P n m ∈ run P n x l ↔ x ≤ m ∧ m < x + l := by
  rw [mem_run]
  constructor
  · rintro ⟨m', h3, h4, h5⟩
    have := near (x := 0) (k := m') (k' := m) (n := n) (by simpa using zF_eq.1 h5) (by omega) (by omega)
    omega
  · rintro ⟨h3, h4⟩; exact ⟨m, h3, h4, rfl⟩

theorem card_run {P : ℕ} {x : ℤ} {l : ℕ} (hl : l ≤ n + 1) : (run P n x l).card = l := by
  unfold run
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k hk k' hk' h
  have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk); have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
  have := near (zF_eq.1 h) (by omega) (by omega)
  omega

theorem run_sub {P : ℕ} {x x' : ℤ} {l l' : ℕ} (h1 : x ≤ x') (h2 : x' + l' ≤ x + l) : run P n x' l' ⊆ run P n x l := by
  intro y hy
  obtain ⟨m, h3, h4, h5⟩ := mem_run.1 hy
  exact mem_run.2 ⟨m, by omega, by omega, h5⟩

theorem run_disj {P : ℕ} {x x' : ℤ} {l l' : ℕ} (h1 : x + l ≤ x') (h2 : x' + l' ≤ x + n + 1) : Disjoint (run P n x l) (run P n x' l') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨m, h3, h4, rfl⟩ := mem_run.1 hy
  have := (mem_run_iff (P := P) (x := x') (l := l') (m := m) (by omega) (by omega)).1 hy'
  omega

theorem run_congr {P : ℕ} {x : ℤ} {l : ℕ} (k : ℤ) : run P n (x + (n + 1) * k) l = run P n x l := by
  unfold run
  refine Finset.image_congr fun i _ => zF_eq.2 (Int.modEq_iff_dvd.2 ⟨-k, by push_cast; ring⟩)

end L85Row.TA

/-! ### Type A: the sides of a diagonal -/

namespace L85Row.TA

open DICTA F16

variable {n : ℕ}

/-- the number of turns that brings the side `[x, x + L]` into the first round of the levels -/
def zz (n κ : ℕ) (x : ℤ) (L : ℕ) : ℤ := -((2 * x + L + κ) / ((n : ℤ) + 3))

theorem zz_iff {κ : ℕ} {x : ℤ} {L : ℕ} {z : ℤ} : zz n κ x L = z ↔ 0 ≤ 2 * x + L + κ + z * ((n : ℤ) + 3) ∧ 2 * x + L + κ + z * ((n : ℤ) + 3) < (n : ℤ) + 3 := by
  have h0 : (0 : ℤ) < (n : ℤ) + 3 := by positivity
  have h1 := Int.emod_nonneg (2 * x + L + κ) h0.ne'
  have h2 := Int.emod_lt_of_pos (2 * x + L + κ) h0
  have h3 := Int.emod_add_mul_ediv (2 * x + L + κ) ((n : ℤ) + 3)
  unfold zz
  constructor
  · rintro rfl
    constructor <;> nlinarith
  · rintro ⟨h4, h5⟩
    have := (Int.ediv_emod_unique h0 (a := 2 * x + L + κ) (r := 2 * x + L + κ + z * ((n : ℤ) + 3)) (q := -z)).2 ⟨by ring, h4, h5⟩
    omega

theorem zz_spec (κ : ℕ) (x : ℤ) (L : ℕ) : 0 ≤ 2 * x + L + κ + zz n κ x L * ((n : ℤ) + 3) ∧ 2 * x + L + κ + zz n κ x L * ((n : ℤ) + 3) < (n : ℤ) + 3 := zz_iff.1 rfl

theorem zz_add (κ : ℕ) (x : ℤ) (L : ℕ) (k : ℤ) : zz n κ (x + ((n + 3 : ℕ) : ℤ) * k) L = zz n κ x L - 2 * k := by
  have h := zz_spec (n := n) κ x L
  rw [zz_iff]
  push_cast
  constructor
  · linarith [h.1]
  · linarith [h.2]

theorem zz_flip (κ : ℕ) (x : ℤ) (L : ℕ) (hL : L ≤ n + 3) : zz n κ (x + L) (n + 3 - L) = zz n κ x L - 1 := by
  have h := zz_spec (n := n) κ x L
  rw [zz_iff, Nat.cast_sub hL]
  push_cast
  constructor
  · linarith [h.1]
  · linarith [h.2]

variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs)

/-- the sign of the side -/
noncomputable def sg (x : ℤ) (L : ℕ) : ℝ := (-1 : ℝ) ^ zz n (kap χ) x L * if wp χ = 0 then 1 else -1

/-- the label of the diagonal with the side `[x, x + L]` -/
noncomputable def lb (x : ℤ) (L : ℕ) : Fin n →₀ ℝ :=
  ((-1 : ℝ) ^ zz n (kap χ) x L) • (uvec (wp χ) n (x + zz n (kap χ) x L) - uvec (wp χ) n (x + L + zz n (kap χ) x L - 1))

/-- the standard tokens of the side -/
noncomputable def sd (x : ℤ) (L : ℕ) : Finset (Fin (n + 1)) := run (wp χ) n (x + zz n (kap χ) x L) (L - 1)

theorem sg_ne (x : ℤ) (L : ℕ) : sg χ x L ≠ 0 := by
  unfold sg
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) ?_
  split_ifs <;> norm_num

theorem uper (P : ℕ) (m k : ℤ) : uvec P n (m + (n + 1) * k) = uvec P n m := by
  have h1 : zF P n (m + (n + 1) * k) = zF P n m := zF_eq.2 (Int.modEq_iff_dvd.2 ⟨-k, by push_cast; ring⟩)
  have h2 : zeta P n (m + (n + 1) * k) = zeta P n m := congrArg Fin.val h1
  unfold uvec; rw [h2]

theorem npow_even (z k : ℤ) : (-1 : ℝ) ^ (z - 2 * k) = (-1 : ℝ) ^ z := by
  rw [zpow_sub₀ (by norm_num), zpow_mul]; norm_num

theorem npow_pred (z : ℤ) : (-1 : ℝ) ^ (z - 1) = -(-1 : ℝ) ^ z := by
  rw [zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one]

theorem sg_add (x : ℤ) (L : ℕ) (k : ℤ) : sg χ (x + ((n + 3 : ℕ) : ℤ) * k) L = sg χ x L := by
  unfold sg; rw [zz_add, npow_even]

theorem sg_flip (x : ℤ) {L : ℕ} (hL : L ≤ n + 3) : sg χ (x + L) (n + 3 - L) = -sg χ x L := by
  unfold sg; rw [zz_flip _ _ _ hL, npow_pred]; ring

theorem lb_add (x : ℤ) (L : ℕ) (k : ℤ) : lb χ (x + ((n + 3 : ℕ) : ℤ) * k) L = lb χ x L := by
  unfold lb; rw [zz_add, npow_even]
  congr 2
  · rw [← uper (wp χ) (x + zz n (kap χ) x L) k]; congr 1; push_cast; ring
  · rw [← uper (wp χ) (x + L + zz n (kap χ) x L - 1) k]; congr 1; push_cast; ring

theorem lb_flip (x : ℤ) {L : ℕ} (hL : L ≤ n + 3) : lb χ (x + L) (n + 3 - L) = lb χ x L := by
  unfold lb; rw [zz_flip _ _ _ hL, npow_pred, Nat.cast_sub hL]
  rw [neg_smul, ← smul_neg, neg_sub]
  congr 2
  · rw [← uper (wp χ) (x + zz n (kap χ) x L) 1]; congr 1; push_cast; ring
  · congr 1; ring

theorem sd_add (x : ℤ) (L : ℕ) (k : ℤ) : sd χ (x + ((n + 3 : ℕ) : ℤ) * k) L = sd χ x L := by
  unfold sd; rw [zz_add, ← run_congr k (x := x + zz n (kap χ) x L)]; congr 1; push_cast; ring

variable (hn : 0 < n)
include hn

/-- the label of a sorted diagonal -/
theorem lb_base {i j : ℕ} (h : EarLimit.Internal (n + 2) (i, j)) : lb χ (i : ℤ) (j - i) ∈ aPos cs ∧ dict χ (lb χ (i : ℤ) (j - i)) = (i, j) := by
  obtain ⟨a, ha, hd⟩ := (dict_bijOn χ).surjOn h
  have hz := exists_turn χ hn ha
  obtain ⟨z, hz⟩ := hz
  have h1 := lift_base χ hn ha z hz
  have hl : HXT41.levIdx χ a < n + 3 := by rw [level_eq χ hn ha]; exact Nat.mod_lt _ (by omega)
  have hij : i + 1 < j := h.1
  have h2 : zz n (kap χ) (i : ℤ) (j - i) = z := by
    rw [zz_iff, Nat.cast_sub (by omega)]
    rw [hd] at hz
    simp only at hz
    constructor
    · have : (0 : ℤ) ≤ HXT41.levIdx χ a := by positivity
      linarith
    · have : (HXT41.levIdx χ a : ℤ) < n + 3 := by exact_mod_cast hl
      linarith
  have h3 : lb χ (i : ℤ) (j - i) = a := by
    rw [h1, hd]
    unfold lb DICTA.liftZ
    rw [h2, Nat.cast_sub (by omega)]
    simp only
    congr 3; ring
  rw [h3]; exact ⟨ha, hd⟩

/-- each side belongs to a sorted diagonal -/
theorem lb_rep (x : ℤ) {L : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) : ∃ i j : ℕ, EarLimit.Internal (n + 2) (i, j) ∧ lb χ x L = lb χ (i : ℤ) (j - i) ∧
    ∃ k : ℤ, (x = i + ((n + 3 : ℕ) : ℤ) * k ∧ x + L = j + ((n + 3 : ℕ) : ℤ) * k) ∨ (x = j + ((n + 3 : ℕ) : ℤ) * k ∧ x + L = i + ((n + 3 : ℕ) : ℤ) * (k + 1)) := by
  have e0 := Int.emod_nonneg x (show ((n + 3 : ℕ) : ℤ) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos x (show (0 : ℤ) < ((n + 3 : ℕ) : ℤ) by omega)
  have e2 := Int.emod_add_mul_ediv x ((n + 3 : ℕ) : ℤ)
  set r := x % ((n + 3 : ℕ) : ℤ) with hr
  set k := x / ((n + 3 : ℕ) : ℤ) with hk
  have e3 : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg e0
  have hx : x = r.toNat + ((n + 3 : ℕ) : ℤ) * k := by rw [e3]; linarith
  by_cases h : r.toNat + L < n + 3
  · refine ⟨r.toNat, r.toNat + L, ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩, ?_, k, .inl ⟨hx, by rw [Nat.cast_add]; linarith⟩⟩
    conv_lhs => rw [hx]
    rw [lb_add]; congr 1; omega
  · refine ⟨r.toNat + L - (n + 3), r.toNat, ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩, ?_, k, .inr ⟨hx, ?_⟩⟩
    · conv_lhs => rw [hx]
      rw [lb_add, ← lb_flip χ (r.toNat : ℤ) (L := L) (by omega), ← lb_add χ _ _ (-1)]
      congr 1
      · push_cast; omega
      · omega
    · rw [Nat.cast_sub (by omega)]; push_cast at hx ⊢; linarith

theorem lb_mem (x : ℤ) {L : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) : lb χ x L ∈ aPos cs := by
  obtain ⟨i, j, h3, h4, _⟩ := lb_rep χ hn x h1 h2
  rw [h4]; exact (lb_base χ hn h3).1

/-- each label is the label of a side -/
theorem lb_surj {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : ∃ (x : ℤ) (L : ℕ), 2 ≤ L ∧ L ≤ n + 1 ∧ a = lb χ x L := by
  have h := dict_internal χ ha
  obtain ⟨h1, h2⟩ := lb_base χ hn h
  have h3 : lb χ ((dict χ a).1 : ℤ) ((dict χ a).2 - (dict χ a).1) = a := (dict_bijOn χ).injOn h1 ha h2
  obtain ⟨g1, g2, g3⟩ := h
  exact ⟨_, _, by omega, by omega, h3.symm⟩

/-- two sides of one diagonal -/
theorem lb_eq {x x' : ℤ} {L L' : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) (h1' : 2 ≤ L') (h2' : L' ≤ n + 1) (h : lb χ x L = lb χ x' L') :
    ∃ k : ℤ, (x' = x + ((n + 3 : ℕ) : ℤ) * k ∧ L' = L) ∨ (x' = x + L + ((n + 3 : ℕ) : ℤ) * k ∧ L' = n + 3 - L) := by
  obtain ⟨i, j, h3, h4, k, h5⟩ := lb_rep χ hn x h1 h2
  obtain ⟨i', j', h3', h4', k', h5'⟩ := lb_rep χ hn x' h1' h2'
  have h6 : (i, j) = (i', j') := by
    rw [← (lb_base χ hn h3).2, ← (lb_base χ hn h3').2, ← h4, ← h4', h]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
  have hn3 : ((n + 3 : ℕ) : ℤ) * (k + 1) = ((n + 3 : ℕ) : ℤ) * k + ((n + 3 : ℕ) : ℤ) := by ring
  have hn3' : ((n + 3 : ℕ) : ℤ) * (k' + 1) = ((n + 3 : ℕ) : ℤ) * k' + ((n + 3 : ℕ) : ℤ) := by ring
  have hs : ((n + 3 : ℕ) : ℤ) * (k' - k) = ((n + 3 : ℕ) : ℤ) * k' - ((n + 3 : ℕ) : ℤ) * k := by ring
  have hs' : ((n + 3 : ℕ) : ℤ) * (k' - k - 1) = ((n + 3 : ℕ) : ℤ) * k' - ((n + 3 : ℕ) : ℤ) * k - ((n + 3 : ℕ) : ℤ) := by ring
  rcases h5 with ⟨h5, h7⟩ | ⟨h5, h7⟩ <;> rcases h5' with ⟨h5', h7'⟩ | ⟨h5', h7'⟩
  · exact ⟨k' - k, .inl ⟨by omega, by omega⟩⟩
  · exact ⟨k' - k, .inr ⟨by omega, by omega⟩⟩
  · exact ⟨k' - k - 1, .inr ⟨by omega, by omega⟩⟩
  · exact ⟨k' - k, .inl ⟨by omega, by omega⟩⟩

/-- the Coxeter element moves the token `m` to the token `m + 1` -/
theorem cox_act {p : Equiv.Perm (Fin (n + 1))} (h : Act cs (χ.prod true * χ.prod false) p) (m : ℤ) : p (zF (wp χ) n m) = zF (wp χ) n (m + 1) := by
  have h1 := h (uvec (wp χ) n m - uvec (wp χ) n (m + 1)) (zF (wp χ) n m)
  rw [cox_udiff χ hn, coords_udiff, coords_udiff] at h1
  have hne : zeta (wp χ) n m ≠ zeta (wp χ) n (m + 1) := by
    intro e
    have := near (x := 0) (n := n) (k := m) (k' := m + 1) (by simpa using zF_eq.1 (Fin.ext e : zF (wp χ) n m = zF (wp χ) n (m + 1))) (by omega) (by omega)
    omega
  have hv : (zF (wp χ) n m).val = zeta (wp χ) n m := rfl
  apply Fin.ext
  change _ = zeta (wp χ) n (m + 1)
  split_ifs at h1 with hw
  · apply edge_pos_vertex (b := zeta (wp χ) n (m + 1 + 1))
    rw [h1, hv]; simp [edge, vertex, hne]
  · apply edge_neg_vertex (a := zeta (wp χ) n (m + 1 + 1))
    rw [h1, hv]; simp [edge, vertex, hne]

theorem run_cox {p : Equiv.Perm (Fin (n + 1))} (h : Act cs (χ.prod true * χ.prod false) p) (x : ℤ) (l : ℕ) :
    (run (wp χ) n x l).image p = run (wp χ) n (x + 1) l := by
  ext y
  rw [Finset.mem_image, mem_run]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, h1, h2, rfl⟩ := mem_run.1 hy
    exact ⟨m + 1, by omega, by omega, (cox_act χ hn h m).symm⟩
  · rintro ⟨m, h1, h2, rfl⟩
    refine ⟨zF (wp χ) n (m - 1), mem_run.2 ⟨m - 1, by omega, by omega, rfl⟩, ?_⟩
    rw [cox_act χ hn h, sub_add_cancel]

/-- **the point of a label** -/
theorem xv_lb (x : ℤ) {L : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) : xv χ (lb χ x L) = sg χ x L • pt (sd χ x L) := by
  obtain ⟨p, hp⟩ := act_ex (cs := cs) (χ.prod true * χ.prod false)
  rw [F44.Bridge.xv_eq_iff, map_smul, act_pt hn hp]
  unfold sd lb sg
  rw [run_cox χ hn hp, ← smul_sub, mul_smul]
  congr 1
  generalize hy : x + zz n (kap χ) x L = y
  have hy2 : x + L + zz n (kap χ) x L - 1 = y + (L - 1 : ℕ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  rw [hy2]
  apply vec_ext; intro z
  obtain ⟨k, hk, rfl⟩ := zF_surj (wp χ) y z
  rw [map_smul, map_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, coords_pt hn, coords_pt hn, card_run (by omega), card_run (by omega), coords_udiff]
  have m1 := mem_run_iff (P := wp χ) (n := n) (x := y) (l := L - 1) (m := y + k) (by omega) (by omega)
  have m2 : zF (wp χ) n (y + k) ∈ run (wp χ) n (y + 1) (L - 1) ↔ 1 ≤ k ∧ k < L := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [show y + ((0 : ℕ) : ℤ) = y by simp]
      have : zF (wp χ) n y = zF (wp χ) n (y + ((n + 1 : ℕ) : ℤ)) := zF_eq.2 (Int.modEq_iff_dvd.2 ⟨1, by ring⟩)
      rw [this, mem_run_iff (by push_cast; omega) (by push_cast; omega)]
      constructor
      · rintro ⟨_, h⟩; exfalso; push_cast at h; have : ((L - 1 : ℕ) : ℤ) ≤ n := by omega
        linarith
      · rintro ⟨h, _⟩; omega
    · rw [mem_run_iff (by omega) (by omega)]; omega
  have m3 : (zF (wp χ) n (y + k)).val = zeta (wp χ) n y ↔ k = 0 := by
    constructor
    · intro h
      have := near (k := (k : ℤ)) (k' := 0) (zF_eq.1 (Fin.ext (h.trans (by rw [zF]; simp)) : zF (wp χ) n (y + k) = zF (wp χ) n (y + 0))) (by omega) (by omega)
      omega
    · rintro rfl; rw [zF]; simp
  have m4 : (zF (wp χ) n (y + k)).val = zeta (wp χ) n (y + (L - 1 : ℕ)) ↔ k = L - 1 := by
    constructor
    · intro h
      have := near (k := (k : ℤ)) (k' := ((L - 1 : ℕ) : ℤ)) (zF_eq.1 (Fin.ext h : zF (wp χ) n (y + k) = zF (wp χ) n (y + (L - 1 : ℕ)))) (by omega) (by omega)
      omega
    · rintro rfl; rfl
  have e1 : (if zF (wp χ) n (y + k) ∈ run (wp χ) n y (L - 1) then (1 : ℝ) else 0) = if k < L - 1 then 1 else 0 := by congr 1; rw [m1, eq_iff_iff]; omega
  have e2 : (if zF (wp χ) n (y + k) ∈ run (wp χ) n (y + 1) (L - 1) then (1 : ℝ) else 0) = if 1 ≤ k ∧ k < L then 1 else 0 := by congr 1; rw [m2]
  rw [e1, e2]
  have e3 : ∀ u v : ℕ, edge u v (zF (wp χ) n (y + k)).val = (if (zF (wp χ) n (y + k)).val = u then 1 else 0) - (if (zF (wp χ) n (y + k)).val = v then 1 else 0) := fun u v => rfl
  have e4 : (if (zF (wp χ) n (y + k)).val = zeta (wp χ) n y then (1 : ℝ) else 0) = if k = 0 then 1 else 0 := by congr 1; rw [m3]
  have e5 : (if (zF (wp χ) n (y + k)).val = zeta (wp χ) n (y + (L - 1 : ℕ)) then (1 : ℝ) else 0) = if k = L - 1 then 1 else 0 := by congr 1; rw [m4]
  have e6 : (((if k < L - 1 then (1 : ℝ) else 0) - ((L - 1 : ℕ) : ℝ) / (n + 1)) - ((if 1 ≤ k ∧ k < L then 1 else 0) - ((L - 1 : ℕ) : ℝ) / (n + 1))) = (if k = 0 then 1 else 0) - if k = L - 1 then 1 else 0 := by
    split_ifs <;> first | omega | ring
  rw [e6]
  by_cases hw : wp χ = 0
  · rw [ite_eq_left hw, ite_eq_left hw, e3, e4, e5, one_mul]
  · rw [ite_eq_right hw, ite_eq_right hw, e3, e4, e5]; ring

end L85Row.TA

namespace L85Row.TA

open DICTA F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {n : ℕ} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs)

/-- the diagonal of `p` has the side `[x, x + L]` of the `(n+3)`-gon, and the `L - 1` tokens `S` are assigned to this side -/
def Sh (p : CPFVtx (Fin n)) (x : ℤ) (L : ℕ) (S : Finset (Fin (n + 1))) : Prop :=
  S.card + 1 = L ∧ 2 ≤ L ∧ L ≤ n + 1 ∧ p = ⟨lb χ x L, sg χ x L • pt S⟩

variable {χ}

theorem Sh.per {p : CPFVtx (Fin n)} {x x' : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))} (h : Sh χ p x L S) (hx : x' ≡ x [ZMOD ((n + 3 : ℕ) : ℤ)]) : Sh χ p x' L S := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hx
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, show x = x' + ((n + 3 : ℕ) : ℤ) * k by linarith, lb_add, sg_add]

theorem Sh.uniq {p p' : CPFVtx (Fin n)} {x : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))} (h : Sh χ p x L S) (h' : Sh χ p' x L S) : p = p' := h.2.2.2.trans h'.2.2.2.symm

theorem Sh.flip (hn : 0 < n) {p : CPFVtx (Fin n)} {x : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))} (h : Sh χ p x L S) : Sh χ p (x + L) (n + 3 - L) Sᶜ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hc
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [h4, lb_flip χ x (by omega), sg_flip χ x (by omega), pt_compl hn, smul_neg, neg_smul, neg_neg]

variable (hn : 0 < n)
include hn

theorem Sh.eq {p : CPFVtx (Fin n)} {x x' : ℤ} {L L' : ℕ} {S S' : Finset (Fin (n + 1))} (h : Sh χ p x L S) (h' : Sh χ p x' L' S') :
    ∃ k : ℤ, (x' = x + ((n + 3 : ℕ) : ℤ) * k ∧ L' = L ∧ S' = S) ∨ (x' = x + L + ((n + 3 : ℕ) : ℤ) * k ∧ L' = n + 3 - L ∧ S' = Sᶜ) := by
  have same : ∀ {S S' : Finset (Fin (n + 1))} {x : ℤ} {L : ℕ}, Sh χ p x L S → Sh χ p x L S' → S' = S := by
    intro S S' x L ⟨h1, h2, h3, h4⟩ ⟨h1', _, _, h4'⟩
    have := congrArg CPFVtx.pt (h4.symm.trans h4')
    simp only at this
    exact (pt_inj hn (by omega) (smul_right_injective _ (sg_ne χ x L) this)).symm
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := lb_eq χ hn h.2.1 h.2.2.1 h'.2.1 h'.2.2.1 (congrArg CPFVtx.root (h.2.2.2.symm.trans h'.2.2.2))
  · refine ⟨k, .inl ⟨h1, h2, ?_⟩⟩
    subst h2
    exact same h (h'.per (Int.modEq_iff_dvd.2 ⟨k, by rw [h1]; ring⟩))
  · refine ⟨k, .inr ⟨h1, h2, ?_⟩⟩
    subst h2
    exact same (h.flip hn) (h'.per (Int.modEq_iff_dvd.2 ⟨k, by rw [h1]; ring⟩))

/-- a label is a side with at most half of the edges -/
theorem side_half {a : Fin n →₀ ℝ} (ha : a ∈ aPos cs) : ∃ (x : ℤ) (L : ℕ), 2 ≤ L ∧ L ≤ n + 1 ∧ 2 * L ≤ n + 3 ∧ a = lb χ x L := by
  obtain ⟨x, L, h1, h2, h3⟩ := lb_surj χ hn ha
  by_cases h : 2 * L ≤ n + 3
  · exact ⟨x, L, h1, h2, h, h3⟩
  · exact ⟨x + L, n + 3 - L, by omega, by omega, by omega, by rw [lb_flip χ x (by omega)]; exact h3⟩

omit hn in
/-- vertices and their sides -/
theorem sh_card_sd {x : ℤ} {L : ℕ} (_h1 : 2 ≤ L) (h2 : L ≤ n + 1) : (sd χ x L).card = L - 1 := card_run (by omega)

/-- the vertex `(a, w x_a)` -/
theorem sh_vertex {w : W} {q : Equiv.Perm (Fin (n + 1))} (hw : Act cs w q) {x : ℤ} {L : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) :
    Sh χ ⟨lb χ x L, F16.CoxeterSystem.geometricRepresentation cs w (xv χ (lb χ x L))⟩ x L ((sd χ x L).image q) := by
  refine ⟨?_, h1, h2, ?_⟩
  · rw [Finset.card_image_of_injective _ q.injective, sh_card_sd h1 h2]; omega
  · rw [xv_lb χ hn x h1 h2, map_smul, act_pt hn hw]

theorem sh_act {p : CPFVtx (Fin n)} {x : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))} (h : Sh χ p x L S) {w : W} {q : Equiv.Perm (Fin (n + 1))} (hw : Act cs w q) :
    Sh χ (act cs w p) x L (S.image q) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [Finset.card_image_of_injective _ q.injective]; exact h1, h2, h3, ?_⟩
  rw [h4]; simp only [act]
  rw [map_smul, act_pt hn hw]

/-- **the rotation turns the polygon by one step and carries the tokens** -/
theorem sh_rx {p : CPFVtx (Fin n)} (hp : p ∈ verts (cpf cs χ)) {x : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))} (h : Sh χ p x L S) : Sh χ (Rx χ p) (x + 1) L S := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have hirr := path_irreducible hn
  have hL : F47.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  have hord := typeA_order χ hn
  have hr : p.root = lb χ x L := by rw [h4]
  have hpt : p.pt = sg χ x L • pt S := by rw [h4]
  have ha := lb_mem χ hn x h2 h3
  obtain ⟨hle, hlev⟩ := HXT41.levIdx_spec cs hirr χ ha
  -- the level of the side
  have hzs := zz_spec (n := n) (kap χ) x L
  have hlv : (HXT41.levIdx χ (lb χ x L) : ℤ) = 2 * x + L + kap χ + zz n (kap χ) x L * ((n : ℤ) + 3) := by
    obtain ⟨i, j, h5, h6, k, h7⟩ := lb_rep χ hn x h2 h3
    have h8 := level_eq χ hn ha
    rw [h6] at h8 ⊢
    rw [(lb_base χ hn h5).2] at h8
    have h9 : (HXT41.levIdx χ (lb χ (i : ℤ) (j - i)) : ℤ) = ((i : ℤ) + j + kap χ) % ((n : ℤ) + 3) := by rw [h8]; push_cast; rfl
    rw [h9]
    have h10 : ((i : ℤ) + j + kap χ) % ((n : ℤ) + 3) = (2 * x + L + kap χ + zz n (kap χ) x L * ((n : ℤ) + 3)) % ((n : ℤ) + 3) := by
      rcases h7 with ⟨h7, h7'⟩ | ⟨h7, h7'⟩
      · apply Int.ModEq.symm; apply Int.modEq_iff_dvd.2
        exact ⟨-(2 * k + zz n (kap χ) x L), by push_cast at h7 h7'; linear_combination -h7 - h7'⟩
      · apply Int.ModEq.symm; apply Int.modEq_iff_dvd.2
        exact ⟨-(2 * k + 1 + zz n (kap χ) x L), by push_cast at h7 h7'; linear_combination -h7 - h7'⟩
    rw [h10, Int.emod_eq_of_lt hzs.1 hzs.2]
  have hrx := F47.OptApi.rx_lift cs χ hL p hp
  rw [hr, hpt, hord] at hrx
  by_cases hc : HXT41.levIdx χ (lb χ x L) < n + 1
  · -- an ordinary step
    have hz : zz n (kap χ) (x + 1) L = zz n (kap χ) x L := by
      rw [zz_iff]
      have : (HXT41.levIdx χ (lb χ x L) : ℤ) + 1 ≤ n + 1 := by exact_mod_cast hc
      constructor <;> linarith [hzs.1, hzs.2]
    have hnot : lb χ x L ∉ lev χ (n + 1) ∪ lev χ (n + 1 + 1) := by
      obtain ⟨i, hi, hu⟩ := hL.2.1 _ ha
      have q1 := hu _ ⟨hle, hlev⟩
      rintro (h | h)
      · have := hu _ ⟨by omega, h⟩; omega
      · have := hu _ ⟨by omega, h⟩; omega
    rw [hrx.2 hnot, F47.Shared.rphi_low cs χ hL (by rw [hord]; exact hc) hlev]
    have e1 : sg χ (x + 1) L = sg χ x L := by unfold sg; rw [hz]
    have e2 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lb χ x L) = lb χ (x + 1) L := by
      unfold lb; rw [hz, map_smul, cox_udiff χ hn]
      congr 3 <;> ring
    rw [e1, e2]
  · -- a top level
    have hz : zz n (kap χ) (x + 1) L = zz n (kap χ) x L - 1 := by
      rw [zz_iff]
      have : (n : ℤ) + 1 ≤ HXT41.levIdx χ (lb χ x L) := by exact_mod_cast (not_lt.1 hc)
      constructor <;> linarith [hzs.1, hzs.2]
    have htop : lb χ x L ∈ lev χ (n + 1) ∪ lev χ (n + 1 + 1) := by
      rcases Nat.lt_or_ge (HXT41.levIdx χ (lb χ x L)) (n + 2) with h | h
      · left; rwa [show HXT41.levIdx χ (lb χ x L) = n + 1 by omega] at hlev
      · right; rwa [show HXT41.levIdx χ (lb χ x L) = n + 1 + 1 by omega] at hlev
    rw [hrx.1 htop, F47.Shared.rphi_top cs χ hL (by rw [hord]; exact htop)]
    have e1 : sg χ (x + 1) L = -sg χ x L := by unfold sg; rw [hz, npow_pred]; ring
    have e2 : -lb χ x L = lb χ (x + 1) L := by
      unfold lb; rw [hz, npow_pred, neg_smul]
      congr 4 <;> ring
    rw [e1, e2, neg_smul]

/-- interleaved sides belong to crossing diagonals -/
theorem cross_of {x x' : ℤ} {L L' : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) (h1' : 2 ≤ L') (h2' : L' ≤ n + 1) (a1 : x < x') (a2 : x' < x + L) (a3 : x + L < x' + L')
    (a4 : x' + L' < x + (n + 3 : ℕ)) : EarLimit.Cross (dict χ (lb χ x L)) (dict χ (lb χ x' L')) := by
  obtain ⟨i, j, h3, h4, k, h5⟩ := lb_rep χ hn x h1 h2
  obtain ⟨i', j', h3', h4', k', h5'⟩ := lb_rep χ hn x' h1' h2'
  rw [h4, h4', (lb_base χ hn h3).2, (lb_base χ hn h3').2]
  obtain ⟨q1, q2, _⟩ := h3; obtain ⟨q1', q2', _⟩ := h3'
  simp only at q1 q2 q1' q2'
  simp only [EarLimit.Cross]
  have hk : k' - k ≤ -2 ∨ k' - k = -1 ∨ k' - k = 0 ∨ k' - k = 1 ∨ 2 ≤ k' - k := by omega
  have e1 : ((n + 3 : ℕ) : ℤ) * (k + 1) = ((n + 3 : ℕ) : ℤ) * k + ((n + 3 : ℕ) : ℤ) := by ring
  have e2 : ((n + 3 : ℕ) : ℤ) * (k' + 1) = ((n + 3 : ℕ) : ℤ) * k' + ((n + 3 : ℕ) : ℤ) := by ring
  have e3 : ((n + 3 : ℕ) : ℤ) * k' = ((n + 3 : ℕ) : ℤ) * k + ((n + 3 : ℕ) : ℤ) * (k' - k) := by ring
  have b1 : k' - k ≤ -2 → ((n + 3 : ℕ) : ℤ) * (k' - k) ≤ ((n + 3 : ℕ) : ℤ) * (-2) := fun h => mul_le_mul_of_nonneg_left h (by omega)
  have b2 : 2 ≤ k' - k → ((n + 3 : ℕ) : ℤ) * 2 ≤ ((n + 3 : ℕ) : ℤ) * (k' - k) := fun h => mul_le_mul_of_nonneg_left h (by omega)
  rcases hk with hk | hk | hk | hk | hk
  · have := b1 hk; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · rw [hk] at e3; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · rw [hk] at e3; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · rw [hk] at e3; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · have := b2 hk; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega

/-- sides that are nested or have no common edge belong to diagonals that do not cross -/
theorem nocross_of {x x' : ℤ} {L L' : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n + 1) (h1' : 2 ≤ L') (h2' : L' ≤ n + 1) (a1 : x ≤ x') (a2 : x' < x + (n + 3 : ℕ))
    (h : x' + L' ≤ x + L ∨ x' = x ∨ (x + L ≤ x' ∧ (x' + L' ≤ x + (n + 3 : ℕ) ∨ x + (n + 3 : ℕ) + L ≤ x' + L'))) : ¬ EarLimit.Cross (dict χ (lb χ x L)) (dict χ (lb χ x' L')) := by
  obtain ⟨i, j, h3, h4, k, h5⟩ := lb_rep χ hn x h1 h2
  obtain ⟨i', j', h3', h4', k', h5'⟩ := lb_rep χ hn x' h1' h2'
  rw [h4, h4', (lb_base χ hn h3).2, (lb_base χ hn h3').2]
  obtain ⟨q1, q2, _⟩ := h3; obtain ⟨q1', q2', _⟩ := h3'
  simp only at q1 q2 q1' q2'
  simp only [EarLimit.Cross]
  have hk : k' - k ≤ -2 ∨ k' - k = -1 ∨ k' - k = 0 ∨ k' - k = 1 ∨ 2 ≤ k' - k := by omega
  have e1 : ((n + 3 : ℕ) : ℤ) * (k + 1) = ((n + 3 : ℕ) : ℤ) * k + ((n + 3 : ℕ) : ℤ) := by ring
  have e2 : ((n + 3 : ℕ) : ℤ) * (k' + 1) = ((n + 3 : ℕ) : ℤ) * k' + ((n + 3 : ℕ) : ℤ) := by ring
  have e3 : ((n + 3 : ℕ) : ℤ) * k' = ((n + 3 : ℕ) : ℤ) * k + ((n + 3 : ℕ) : ℤ) * (k' - k) := by ring
  have b1 : k' - k ≤ -2 → ((n + 3 : ℕ) : ℤ) * (k' - k) ≤ ((n + 3 : ℕ) : ℤ) * (-2) := fun h => mul_le_mul_of_nonneg_left h (by omega)
  have b2 : 2 ≤ k' - k → ((n + 3 : ℕ) : ℤ) * 2 ≤ ((n + 3 : ℕ) : ℤ) * (k' - k) := fun h => mul_le_mul_of_nonneg_left h (by omega)
  rcases hk with hk | hk | hk | hk | hk
  · have := b1 hk; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · rw [hk] at e3; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · rw [hk] at e3; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · rw [hk] at e3; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega
  · have := b2 hk; rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> omega

omit hn in
/-- the standard tokens of nested sides -/
theorem sd_nest {x x' : ℤ} {L L' : ℕ} (h1 : 2 ≤ L) (_h2 : L ≤ n + 1) (h1' : 2 ≤ L') (_h2' : L' ≤ n + 1) (a1 : x ≤ x') (a2 : x' + L' ≤ x + L) : sd χ x' L' ⊆ sd χ x L := by
  have hz := zz_spec (n := n) (kap χ) x L
  have hz' := zz_spec (n := n) (kap χ) x' L'
  set z := zz n (kap χ) x L with hzd
  set z' := zz n (kap χ) x' L' with hzd'
  have hd : z' = z - 1 ∨ z' = z ∨ z' = z + 1 := by
    have b1 : ¬ z' ≤ z - 2 := by intro h; nlinarith
    have b2 : ¬ z + 2 ≤ z' := by intro h; nlinarith
    omega
  unfold sd
  rw [← hzd, ← hzd']
  have g1 : ((L - 1 : ℕ) : ℤ) = L - 1 := by omega
  have g2 : ((L' - 1 : ℕ) : ℤ) = L' - 1 := by omega
  rcases hd with hd | hd | hd <;> rw [hd] at hz' ⊢
  · have : x + 1 ≤ x' := by
      by_contra h
      have : x' = x := by omega
      have : z = z - 1 := by
        have e : (z - 1) * ((n : ℤ) + 3) = z * ((n : ℤ) + 3) - ((n : ℤ) + 3) := by ring
        rw [e] at hz'; omega
      omega
    exact run_sub (by omega) (by omega)
  · exact run_sub (by omega) (by omega)
  · have : x' + L' + 1 ≤ x + L := by
      by_contra h
      have : z = z + 1 := by
        have e : (z + 1) * ((n : ℤ) + 3) = z * ((n : ℤ) + 3) + ((n : ℤ) + 3) := by ring
        rw [e] at hz'; omega
      omega
    exact run_sub (by omega) (by omega)

omit hn in
/-- the standard tokens of sides without a common edge -/
theorem sd_disj {x x' : ℤ} {L L' : ℕ} (h1 : 2 ≤ L) (_h2 : L ≤ n + 1) (h1' : 2 ≤ L') (_h2' : L' ≤ n + 1) (a1 : x + L ≤ x') (a2 : x' + L' ≤ x + (n + 3 : ℕ)) : Disjoint (sd χ x L) (sd χ x' L') := by
  have hz := zz_spec (n := n) (kap χ) x L
  have hz' := zz_spec (n := n) (kap χ) x' L'
  set z := zz n (kap χ) x L with hzd
  set z' := zz n (kap χ) x' L' with hzd'
  push_cast at a2
  have hd : z' = z - 2 ∨ z' = z - 1 ∨ z' = z := by
    have b1 : ¬ z' ≤ z - 3 := by intro h; nlinarith
    have b2 : ¬ z + 1 ≤ z' := by intro h; nlinarith
    omega
  unfold sd
  rw [← hzd, ← hzd']
  have g1 : ((L - 1 : ℕ) : ℤ) = L - 1 := by omega
  have g2 : ((L' - 1 : ℕ) : ℤ) = L' - 1 := by omega
  rcases hd with hd | hd | hd <;> rw [hd] at hz' ⊢
  · have e : (z - 2) * ((n : ℤ) + 3) = z * ((n : ℤ) + 3) - 2 * ((n : ℤ) + 3) := by ring
    rw [e] at hz'
    exact run_disj (by omega) (by omega)
  · exact run_disj (by omega) (by omega)
  · exact run_disj (by omega) (by omega)

end L85Row.TA

/-! ### one permutation for a laminar family -/

namespace L85Row

/-- some permutation moves `A` to `B` and only elements of `A ∪ B` -/
theorem perm_move {X : Type} [Fintype X] [DecidableEq X] (A B : Finset X) (hc : A.card = B.card) : ∃ g : Equiv.Perm X, A.image g = B ∧ ∀ x, x ∉ A → x ∉ B → g x = x := by
  let p : X → Prop := fun x => x ∈ A ∪ B
  let A' : Finset {x // p x} := Finset.univ.filter fun x => x.1 ∈ A
  let B' : Finset {x // p x} := Finset.univ.filter fun x => x.1 ∈ B
  have hA : A'.map (Function.Embedding.subtype p) = A := by
    ext x; simp only [A', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop]
    exact ⟨fun ⟨y, h1, _, h2⟩ => h2 ▸ h1, fun h => ⟨x, h, Finset.mem_union_left _ h, rfl⟩⟩
  have hB : B'.map (Function.Embedding.subtype p) = B := by
    ext x; simp only [B', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop]
    exact ⟨fun ⟨y, h1, _, h2⟩ => h2 ▸ h1, fun h => ⟨x, h, Finset.mem_union_right _ h, rfl⟩⟩
  have hc' : A'.card = B'.card := by rw [← Finset.card_map (Function.Embedding.subtype p), hA, hc, ← hB, Finset.card_map]
  let e : {x // x ∈ A'} ≃ {x // x ∈ B'} := Finset.equivOfCardEq hc'
  let g' : Equiv.Perm {x // p x} := e.extendSubtype
  refine ⟨Equiv.Perm.ofSubtype g', ?_, fun x h1 h2 => Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp only [p, Finset.mem_union, not_or]; exact ⟨h1, h2⟩)⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hp : p x := Finset.mem_union_left _ hx
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hp]
    have h1 : (⟨x, hp⟩ : {x // p x}) ∈ A' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    have h2 := Equiv.extendSubtype_mem e _ h1
    exact (Finset.mem_filter.1 h2).2
  · rw [Finset.card_image_of_injective _ (Equiv.injective _), hc]

/-- Two families of finite sets with the same sizes, in which any two members are nested, or disjoint, in the same way, are moved to each other by one permutation. -/
theorem common {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι] (I S : ι → Finset X) : ∀ (m : ℕ) (F : Finset ι), F.card = m → (∀ i ∈ F, (I i).card = (S i).card) →
    (∀ i ∈ F, ∀ j ∈ F, (I i ⊆ I j ∧ S i ⊆ S j) ∨ (I j ⊆ I i ∧ S j ⊆ S i) ∨ (Disjoint (I i) (I j) ∧ Disjoint (S i) (S j))) → ∃ v : Equiv.Perm X, ∀ i ∈ F, (I i).image v = S i := by
  intro m
  induction m with
  | zero => intro F hF _ _; rw [Finset.card_eq_zero.1 hF]; exact ⟨1, fun i hi => absurd hi (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro F hF hc h
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image F (fun i => (I i).card) (Finset.card_pos.1 (by omega))
    obtain ⟨v, hv⟩ := ih (F.erase i0) (by rw [Finset.card_erase_of_mem hi0, hF]; rfl) (fun i hi => hc i (Finset.mem_of_mem_erase hi))
      (fun i hi j hj => h i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
    obtain ⟨g, hg1, hg2⟩ := perm_move ((I i0).image v) (S i0) (by rw [Finset.card_image_of_injective _ v.injective, hc i0 hi0])
    refine ⟨g * v, fun i hi => ?_⟩
    have e : ∀ T : Finset X, T.image (g * v) = (T.image v).image g := fun T => by rw [Finset.image_image]; rfl
    rw [e]
    by_cases hii : i = i0
    · rw [hii]; exact hg1
    have hvi := hv i (Finset.mem_erase.2 ⟨hii, hi⟩)
    rw [hvi]
    have key : ((I i0).image v ⊆ S i ∧ S i0 ⊆ S i) ∨ (Disjoint ((I i0).image v) (S i) ∧ Disjoint (S i0) (S i)) := by
      rcases h i0 hi0 i hi with h1 | h1 | h1
      · exact .inl ⟨by rw [← hvi]; exact Finset.image_subset_image h1.1, h1.2⟩
      · have e1 : I i = I i0 := Finset.eq_of_subset_of_card_le h1.1 (hmin i hi)
        have e2 : S i = S i0 := Finset.eq_of_subset_of_card_le h1.2 (by rw [← hc i hi, ← hc i0 hi0, e1])
        exact .inl ⟨by rw [← hvi, e1], by rw [e2]⟩
      · refine .inr ⟨?_, h1.2⟩
        rw [← hvi]; exact (Finset.disjoint_image v.injective).2 h1.1
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · by_cases hxA : x ∈ (I i0).image v
        · exact k2 (hg1 ▸ Finset.mem_image_of_mem g hxA)
        · by_cases hxB : x ∈ S i0
          · by_contra hy'
            -- `g` permutes `A ∪ B`
            have hgx : g x ∉ (I i0).image v ∧ g x ∉ S i0 := ⟨fun h => hy' (k1 h), fun h => hy' (k2 h)⟩
            have := hg2 (g x) hgx.1 hgx.2
            rw [g.injective this] at hgx; exact hgx.2 hxB
          · rw [hg2 x hxA hxB]; exact hx
      · rw [hg2 x (fun h => Finset.disjoint_left.1 k1 h hx) (fun h => Finset.disjoint_left.1 k2 h hx)]; exact hx
    · rw [Finset.card_image_of_injective _ g.injective]

end L85Row

namespace L85Row.TA

open DICTA F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {n : ℕ} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
include hn

/-- the three relations of two sides -/
def Tri (N : ℕ) {X : Type} (x : ℤ) (L : ℕ) (S : Finset X) (x' : ℤ) (L' : ℕ) (S' : Finset X) : Prop :=
  (x' + L' ≤ x + L ∧ S' ⊆ S) ∨ (x' = x ∧ x + L ≤ x' + L' ∧ S ⊆ S') ∨ (x + L ≤ x' ∧ (x' + L' ≤ x + N → Disjoint S S'))

/-- each side of a vertex of the face `{(a, w x_a)}` carries its standard tokens, moved by `w` -/
theorem face_side {σ : Finset (CPFVtx (Fin n))} {f : Finset (Fin n →₀ ℝ)} {w : W} (h : ∀ v : CPFVtx (Fin n), v ∈ σ ↔ ∃ a ∈ f, (⟨a, F16.CoxeterSystem.geometricRepresentation cs w (xv χ a)⟩ : CPFVtx (Fin n)) = v)
    {q : Equiv.Perm (Fin (n + 1))} (hq : Act cs w q) {p : CPFVtx (Fin n)} (hp : p ∈ σ) {x : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))} (hs : Sh χ p x L S) : lb χ x L ∈ f ∧ S = (sd χ x L).image q := by
  obtain ⟨a, ha, rfl⟩ := (h p).1 hp
  have e : a = lb χ x L := congrArg CPFVtx.root hs.2.2.2
  subst e
  refine ⟨ha, ?_⟩
  obtain ⟨k, h1 | h1⟩ := (sh_vertex hn hq hs.2.1 hs.2.2.1).eq hn hs
  · exact h1.2.2
  · exfalso
    have h2 := h1.1; have h3 := h1.2.1
    have hL := hs.2.1; have hL' := hs.2.2.1
    have : (0 : ℤ) = L + ((n + 3 : ℕ) : ℤ) * k := by linarith
    rcases lt_or_ge k 0 with hk | hk
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0 : ℤ) ≤ ((n + 3 : ℕ) : ℤ) by omega)
      omega
    · have := mul_nonneg (show (0 : ℤ) ≤ ((n + 3 : ℕ) : ℤ) by omega) hk
      omega

theorem pairA {σ : Finset (CPFVtx (Fin n))} (hσ : σ ∈ cpf cs χ) {p p' : CPFVtx (Fin n)} {x x' : ℤ} {L L' : ℕ} {S S' : Finset (Fin (n + 1))} (hp : p ∈ σ) (hp' : p' ∈ σ) (h : Sh χ p x L S)
    (h' : Sh χ p' x' L' S') (hL : 2 * L ≤ n + 3) (hL' : 2 * L' ≤ n + 3) (hx : x ≤ x') : Tri (n + 3) x L S x' L' S' := by
  obtain ⟨f, hf, w, hw⟩ := (F16.CpfApi.mem_cpf_iff cs χ σ).1 hσ
  obtain ⟨q, hq⟩ := act_ex (cs := cs) w
  obtain ⟨m1, e1⟩ := face_side χ hn hw hq hp h
  obtain ⟨m2, e2⟩ := face_side χ hn hw hq hp' h'
  have b := h.2.1; have b2 := h.2.2.1; have b' := h'.2.1; have b2' := h'.2.2.1
  by_cases c1 : x + L ≤ x'
  · refine .inr (.inr ⟨c1, fun h4 => ?_⟩)
    rw [e1, e2, Finset.disjoint_image q.injective]
    exact sd_disj b b2 b' b2' c1 h4
  by_cases c2 : x' + L' ≤ x + L
  · refine .inl ⟨c2, ?_⟩
    rw [e1, e2]; exact Finset.image_subset_image (sd_nest b b2 b' b2' hx c2)
  by_cases c3 : x' = x
  · refine .inr (.inl ⟨c3, by omega, ?_⟩)
    rw [e1, e2]; exact Finset.image_subset_image (sd_nest b' b2' b b2 (by omega) (by omega))
  · exfalso
    have hc := cross_of (χ := χ) hn b b2 b' b2' (show x < x' by omega) (by omega) (by omega) (by omega)
    have hne : lb χ x L ≠ lb χ x' L' := by
      intro e; rw [e] at hc; simp only [EarLimit.Cross] at hc; omega
    exact ((compat_iff χ hn (lb_mem χ hn x b b2) (lb_mem χ hn x' b' b2')).1 (((F16.CpfApi.mem_gammaC_iff χ f).1 hf).2 _ m1 _ m2 hne)).2 hc

theorem faceA (σ : Finset (CPFVtx (Fin n))) (h1 : ∀ p ∈ σ, ∃ x L S, Sh χ p x L S ∧ 2 * L ≤ n + 3)
    (h2 : ∀ p ∈ σ, ∀ p' ∈ σ, ∀ {x L S x' L' S'}, Sh χ p x L S → Sh χ p' x' L' S' → 2 * L ≤ n + 3 → 2 * L' ≤ n + 3 → x ≤ x' → Tri (n + 3) x L S x' L' S') : σ ∈ cpf cs χ := by
  classical
  -- each vertex gets one short side that starts in the first round
  have h3 : ∀ p : CPFVtx (Fin n), p ∈ σ → ∃ y : ℤ × ℕ × Finset (Fin (n + 1)), Sh χ p y.1 y.2.1 y.2.2 ∧ 2 * y.2.1 ≤ n + 3 ∧ 0 ≤ y.1 ∧ y.1 < ((n + 3 : ℕ) : ℤ) := by
    intro p hp
    obtain ⟨x, L, S, h4, h5⟩ := h1 p hp
    refine ⟨(x % ((n + 3 : ℕ) : ℤ), L, S), h4.per (Int.mod_modEq _ _), h5, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  let g : CPFVtx (Fin n) → ℤ × ℕ × Finset (Fin (n + 1)) := fun p => if hp : p ∈ σ then (h3 p hp).choose else (0, 0, ∅)
  have hg : ∀ p ∈ σ, Sh χ p (g p).1 (g p).2.1 (g p).2.2 ∧ 2 * (g p).2.1 ≤ n + 3 ∧ 0 ≤ (g p).1 ∧ (g p).1 < ((n + 3 : ℕ) : ℤ) := by
    intro p hp; simp only [g]; rw [dite_eq_left hp]; exact (h3 p hp).choose_spec
  -- two sides: nested or apart, with their tokens and with the standard tokens
  have rel : ∀ p ∈ σ, ∀ p' ∈ σ, (g p).1 ≤ (g p').1 →
      ((sd χ (g p).1 (g p).2.1 ⊆ sd χ (g p').1 (g p').2.1 ∧ (g p).2.2 ⊆ (g p').2.2) ∨ (sd χ (g p').1 (g p').2.1 ⊆ sd χ (g p).1 (g p).2.1 ∧ (g p').2.2 ⊆ (g p).2.2) ∨
        (Disjoint (sd χ (g p).1 (g p).2.1) (sd χ (g p').1 (g p').2.1) ∧ Disjoint (g p).2.2 (g p').2.2)) ∧
      ¬ EarLimit.Cross (dict χ (lb χ (g p).1 (g p).2.1)) (dict χ (lb χ (g p').1 (g p').2.1)) := by
    intro p hp p' hp' hle
    obtain ⟨s1, l1, r1, r2⟩ := hg p hp
    obtain ⟨s2, l2, r1', r2'⟩ := hg p' hp'
    have b := s1.2.1; have b2 := s1.2.2.1; have b' := s2.2.1; have b2' := s2.2.2.1
    have t1 := h2 p hp p' hp' s1 s2 l1 l2 hle
    have hs1 : Sh χ p ((g p).1 + ((n + 3 : ℕ) : ℤ)) (g p).2.1 (g p).2.2 := s1.per (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
    have t2 := h2 p' hp' p hp s2 hs1 l2 l1 (by omega)
    have esd : sd χ ((g p).1 + ((n + 3 : ℕ) : ℤ)) (g p).2.1 = sd χ (g p).1 (g p).2.1 := by
      have := sd_add χ (g p).1 (g p).2.1 1; rwa [mul_one] at this
    rcases t1 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
    · exact ⟨.inr (.inl ⟨sd_nest b b2 b' b2' hle a1, a2⟩), nocross_of hn b b2 b' b2' hle (by omega) (.inl a1)⟩
    · exact ⟨.inl ⟨sd_nest b' b2' b b2 (by omega) a2, a3⟩, nocross_of hn b b2 b' b2' hle (by omega) (.inr (.inl a1))⟩
    · rcases t2 with ⟨c1, c2⟩ | ⟨c1, _⟩ | ⟨c1, _⟩
      · refine ⟨.inl ⟨?_, c2⟩, nocross_of hn b b2 b' b2' hle (by omega) (.inr (.inr ⟨a1, .inr (by omega)⟩))⟩
        rw [← esd]; exact sd_nest b' b2' b b2 (by omega) c1
      · omega
      · exact ⟨.inr (.inr ⟨sd_disj b b2 b' b2' a1 (by omega), a2 (by omega)⟩), nocross_of hn b b2 b' b2' hle (by omega) (.inr (.inr ⟨a1, .inl (by omega)⟩))⟩
  obtain ⟨v, hv⟩ := common (fun p => sd χ (g p).1 (g p).2.1) (fun p => (g p).2.2) σ.card σ rfl
    (fun p hp => by have s1 := (hg p hp).1; rw [sh_card_sd s1.2.1 s1.2.2.1]; have := s1.1; omega) (by
      intro p hp p' hp'
      rcases le_total (g p).1 (g p').1 with h | h
      · exact (rel p hp p' hp' h).1
      · rcases (rel p' hp' p hp h).1 with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr ⟨h.1.symm, h.2.symm⟩))
  obtain ⟨w, hw⟩ := act_surj (cs := cs) v
  refine (F16.CpfApi.mem_cpf_iff cs χ σ).2 ⟨σ.image CPFVtx.root, ?_, w, fun p => ?_⟩
  · refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      have s1 := (hg p hp).1
      rw [show p.root = _ from congrArg CPFVtx.root s1.2.2.2]
      exact lb_mem χ hn _ s1.2.1 s1.2.2.1
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hb
      have s1 := (hg p hp).1; have s2 := (hg p' hp').1
      have e1 : p.root = _ := congrArg CPFVtx.root s1.2.2.2
      have e2 : p'.root = _ := congrArg CPFVtx.root s2.2.2.2
      simp only at e1 e2
      rw [compat_iff χ hn (by rw [e1]; exact lb_mem χ hn _ s1.2.1 s1.2.2.1) (by rw [e2]; exact lb_mem χ hn _ s2.2.1 s2.2.2.1)]
      refine ⟨hab, ?_⟩
      rw [e1, e2]
      rcases le_total (g p).1 (g p').1 with h | h
      · exact (rel p hp p' hp' h).2
      · intro hc; refine (rel p' hp' p hp h).2 ?_
        simp only [EarLimit.Cross] at hc ⊢; omega
  · -- the vertex of the label of `p` is `p`
    have key : ∀ p ∈ σ, (⟨p.root, F16.CoxeterSystem.geometricRepresentation cs w (xv χ p.root)⟩ : CPFVtx (Fin n)) = p := by
      intro p hp
      have s1 := (hg p hp).1
      have e1 : p.root = lb χ (g p).1 (g p).2.1 := congrArg CPFVtx.root s1.2.2.2
      have s2 := sh_vertex hn hw (χ := χ) (x := (g p).1) s1.2.1 s1.2.2.1
      have h4 : (sd χ (g p).1 (g p).2.1).image v = (g p).2.2 := hv p hp
      rw [h4] at s2
      rw [e1]; exact s2.uniq s1
    constructor
    · intro hp; exact ⟨p.root, Finset.mem_image_of_mem _ hp, key p hp⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      rw [key p hp]; exact hp

theorem modelA {M e : ℕ} {j' q' : ℤ} {u ν : Equiv.Perm (Fin (n + 1))} {T₁ T₂ : CPFVtx (Fin n) → CPFVtx (Fin n)} (hN : n + 3 = M * e) (hM : 1 ≤ M) (he : 2 ≤ e)
    (co : ∃ x y z : ℤ, x * j' + y * q' + z * e = 1) (hcm : Commute u ν)
    (h1 : ∀ p ∈ verts (cpf cs χ), T₁ p ∈ verts (cpf cs χ) ∧ ∀ {x L S}, Sh χ p x L S → Sh χ (T₁ p) (x + M * j') L (S.image u)) (i1 : Set.InjOn T₁ (verts (cpf cs χ) : Set (CPFVtx (Fin n))))
    (h2 : ∀ p ∈ verts (cpf cs χ), T₂ p ∈ verts (cpf cs χ) ∧ ∀ {x L S}, Sh χ p x L S → Sh χ (T₂ p) (x + M * q') L (S.image ν)) (i2 : Set.InjOn T₂ (verts (cpf cs χ) : Set (CPFVtx (Fin n)))) :
    CutModel (cpf cs χ) (fun s => s.image T₁ = s ∧ s.image T₂ = s) (n + 3) M e j' q' u ν (Sh χ) := by
  have hvert : ∀ {σ : Finset (CPFVtx (Fin n))}, σ ∈ cpf cs χ → ∀ p ∈ σ, p ∈ verts (cpf cs χ) := fun hσ p hp => F44.Vert.mem_verts_of_mem_face cs χ hσ hp
  have hNz : ((n + 3 : ℕ) : ℤ) = M * e := by rw [hN]; push_cast; ring
  refine
    { hN := hN, hM := hM, he := he, co := co, comm := hcm
      per := fun h hx => h.per hx
      uniq := fun h h' => h.uniq h'
      card := fun h => ⟨h.1, h.2.1⟩
      pos := ?_
      ex := fun x L S hL hLM hS _ => ⟨⟨lb χ x L, sg χ x L • pt S⟩, hS, hL, ?_, rfl⟩
      down := fun σ hσ σ' hs => (F16.CpfApi.cpf_isComplex cs χ).2 σ hσ σ' hs
      pair := by intro σ hσ p p' x L S x' L' S' hp hp' h h' hL hL' hx; exact pairA χ hn hσ hp hp' h h' hL hL' hx
      face := fun σ a1 a2 => faceA χ hn σ a1 a2
      short := ?_
      mv := ?_
      mvc := ?_ }
  · intro p x L S x' L' S' h h' hL hL' hadm
    obtain ⟨k, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩⟩ := h.eq hn h'
    · refine ⟨k2, 0, 0, Int.modEq_iff_dvd.2 ⟨-k, by rw [k1]; ring⟩, ?_⟩
      rw [k3, GA_zero]; simp
    · -- a diameter
      have e2 : e = 2 := by
        have : 2 * L ≤ M * e := by rw [← hN]; nlinarith
        by_contra hne
        have : M * 3 ≤ M * e := Nat.mul_le_mul_left _ (by omega)
        omega
      subst e2
      have hLM : L = M := by omega
      obtain ⟨a, b, z, hab⟩ := co
      have hodd : (((a * j' + b * q' : ℤ)) : ZMod 2) = 1 := by
        have : ((a * j' + b * q' : ℤ) : ZMod 2) + ((z * (2 : ℕ) : ℤ) : ZMod 2) = 1 := by rw [← Int.cast_add, hab, Int.cast_one]
        have h0 : ((z * (2 : ℕ) : ℤ) : ZMod 2) = 0 := by
          rw [Int.cast_mul]; have : (((2 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
          rw [this, mul_zero]
        rwa [h0, add_zero] at this
      refine ⟨by omega, a, b, ?_, ?_⟩
      · refine Int.modEq_iff_dvd.2 ⟨-k - z, ?_⟩
        rw [k1, hLM]; push_cast at hNz ⊢; linear_combination (M : ℤ) * hab + z * hNz
      · have hd := hadm a b (by rw [hodd]; decide)
        have hc1 := h.1; have hc2 := h'.1
        have hcc := Finset.card_compl_add_card S
        rw [Fintype.card_fin] at hcc
        rw [k3]
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro y hy; rw [Finset.mem_compl]; exact fun hy' => Finset.disjoint_left.1 hd hy' hy
        · rw [Finset.card_image_of_injective _ (Equiv.injective _)]; omega
  · have : 2 * M ≤ M * e := by nlinarith
    omega
  · intro σ hσ _ p hp
    obtain ⟨ha, w, hw⟩ := (F44.Vert.mem_verts_cpf cs χ p).1 (hvert hσ p hp)
    obtain ⟨q, hq⟩ := act_ex (cs := cs) w
    obtain ⟨x, L, l1, l2, l3, l4⟩ := side_half (χ := χ) hn ha
    refine ⟨x, L, (sd χ x L).image q, ?_, l3⟩
    have := sh_vertex hn hq (χ := χ) (x := x) l1 l2
    rw [← l4, ← hw] at this
    exact this
  · intro σ hσ ⟨inv1, inv2⟩ p x L S hp h hL s b
    -- both maps, iterated
    have it1 : ∀ (m : ℕ) (p : CPFVtx (Fin n)) (x : ℤ) (S : Finset (Fin (n + 1))), p ∈ σ → Sh χ p x L S → ∃ p' ∈ σ, Sh χ p' (x + M * (m * j')) L (S.image (u ^ m)) := by
      intro m
      induction m with
      | zero => intro p x S hp h; exact ⟨p, hp, by simpa using h⟩
      | succ m ih =>
        intro p x S hp h
        obtain ⟨p', hp', h'⟩ := ih p x S hp h
        refine ⟨T₁ p', inv1 ▸ Finset.mem_image_of_mem T₁ hp', ?_⟩
        have := (h1 p' (hvert hσ p' hp')).2 h'
        rw [Finset.image_image] at this
        convert this using 1
        · push_cast; ring
        · rw [pow_succ']; rfl
    have it2 : ∀ (m : ℕ) (p : CPFVtx (Fin n)) (x : ℤ) (S : Finset (Fin (n + 1))), p ∈ σ → Sh χ p x L S → ∃ p' ∈ σ, Sh χ p' (x + M * (m * q')) L (S.image (ν ^ m)) := by
      intro m
      induction m with
      | zero => intro p x S hp h; exact ⟨p, hp, by simpa using h⟩
      | succ m ih =>
        intro p x S hp h
        obtain ⟨p', hp', h'⟩ := ih p x S hp h
        refine ⟨T₂ p', inv2 ▸ Finset.mem_image_of_mem T₂ hp', ?_⟩
        have := (h2 p' (hvert hσ p' hp')).2 h'
        rw [Finset.image_image] at this
        convert this using 1
        · push_cast; ring
        · rw [pow_succ']; rfl
    -- exponents that are not negative
    have nn : ∀ (g : Equiv.Perm (Fin (n + 1))) (s : ℤ), ∃ m : ℕ, g ^ s = g ^ m ∧ ∃ c : ℤ, (m : ℤ) = s + e * c := by
      intro g s
      have ho : 0 < orderOf g := orderOf_pos g
      have hq : (0 : ℤ) < (orderOf g * e : ℕ) := by have := Nat.mul_pos ho (show 0 < e by omega); omega
      have e0 := Int.emod_nonneg s hq.ne'
      have e2 := Int.emod_add_mul_ediv s ((orderOf g * e : ℕ) : ℤ)
      refine ⟨(s % ((orderOf g * e : ℕ) : ℤ)).toNat, ?_, -(orderOf g * (s / ((orderOf g * e : ℕ) : ℤ))), ?_⟩
      · rw [← zpow_natCast, Int.toNat_of_nonneg e0]
        conv_lhs => rw [← e2]
        rw [zpow_add, Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      · rw [Int.toNat_of_nonneg e0]; push_cast at e2 ⊢; linarith
    obtain ⟨m1, g1, c1, g2⟩ := nn u s
    obtain ⟨m2, g3, c2, g4⟩ := nn ν b
    obtain ⟨p1, q1, q2⟩ := it2 m2 p x S hp h
    obtain ⟨p2, q3, q4⟩ := it1 m1 p1 _ _ q1 q2
    refine ⟨p2, q3, ?_⟩
    rw [Finset.image_image] at q4
    have e5 : S.image (GA u ν s b) = S.image (⇑(u ^ m1) ∘ ⇑(ν ^ m2)) := by unfold GA; rw [g1, g3]; rfl
    rw [e5]
    refine q4.per (Int.modEq_iff_dvd.2 ⟨c1 * j' + c2 * q', ?_⟩)
    rw [hNz, g2, g4]; ring
  · intro σ hσ h
    have key : ∀ (T : CPFVtx (Fin n) → CPFVtx (Fin n)), Set.InjOn T (verts (cpf cs χ) : Set (CPFVtx (Fin n))) → (∀ p ∈ σ, T p ∈ σ) → σ.image T = σ := by
      intro T hi hm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy; exact hm p hp
      · rw [Finset.card_image_of_injOn (hi.mono fun p hp => hvert hσ p hp)]
    constructor
    · refine key T₁ i1 fun p hp => ?_
      obtain ⟨x, L, S, a1, _, a3⟩ := h p hp
      obtain ⟨p', hp', a4⟩ := a3 1 0
      have a5 := (h1 p (hvert hσ p hp)).2 a1
      have : GA u ν 1 0 = u := by simp [GA]
      rw [this, show (1 : ℤ) * j' + 0 * q' = j' by ring] at a4
      rw [a5.uniq a4]; exact hp'
    · refine key T₂ i2 fun p hp => ?_
      obtain ⟨x, L, S, a1, _, a3⟩ := h p hp
      obtain ⟨p', hp', a4⟩ := a3 0 1
      have a5 := (h2 p (hvert hσ p hp)).2 a1
      have : GA u ν 0 1 = ν := by simp [GA]
      rw [this, show (0 : ℤ) * j' + 1 * q' = q' by ring] at a4
      rw [a5.uniq a4]; exact hp'

end L85Row.TA

namespace L85Row

open F16 F18 HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Gen
variable {Tok : Type} [Fintype Tok] [DecidableEq Tok] {u ν : Equiv.Perm Tok}

/-- the weight of the residual part is free -/
theorem Cls.relast {e : ℕ} {j' q' : ℤ} {t : ℕ} {a : Fin (t + 1) → ℕ} {cl : Tok → Fin (t + 1) × ZMod e} (h : Cls e j' q' u ν t a cl) (R : ℕ) :
    Cls e j' q' u ν t (Function.update a (Fin.last t) R) cl where
  act := h.act
  cen := h.cen
  conn := h.conn
  card := fun i p hi => by rw [Function.update_of_ne hi]; exact h.card i p hi
  pos := fun i hi => by rw [Function.update_of_ne hi]; exact h.pos i hi

/-- if fewer than `N` tokens are free, the invariant faces are the unions of atoms over a weighted interval complex -/
theorem CutModel.rows {U : Type} [DecidableEq U] {Y : Finset (Finset U)} {Inv : Finset U → Prop} {N M e : ℕ} {j' q' : ℤ} {Sh : U → ℤ → ℕ → Finset Tok → Prop}
    (J : CutModel Y Inv N M e j' q' u ν Sh)
    (hfew : ∀ F : Finset Tok, (∀ l ∈ F, ∀ s b, GA u ν s b l = l → ((s * j' + b * q' : ℤ) : ZMod e) = 0) → F.card < N) :
    ∃ (t : ℕ) (a : Fin (t + 1) → ℕ) (Ψ : L85Punct.Arc (Fin (t + 1) × ZMod e) → Finset U), (∀ i, 1 ≤ a i) ∧ Pack a Y Inv Ψ := by
  have he := J.he
  obtain ⟨t, a, cl, hc, _, hs⟩ := cls_exists J.comm (show 1 ≤ e by omega) J.co 1
  have h1 : e * (∑ i : Fin t, a i.castSucc) < N := by
    rw [hs]
    refine hfew _ fun l hl s b h2 => ?_
    by_contra h3
    exact (Finset.mem_filter.1 hl).2 ((hc.cen l).2 ⟨s, b, h2, h3⟩)
  have h2 : ∑ i : Fin t, a i.castSucc < M := by
    rw [J.hN, mul_comm M e] at h1; exact Nat.lt_of_mul_lt_mul_left h1
  let R := M - ∑ i : Fin t, a i.castSucc
  let a' := Function.update a (Fin.last t) R
  have ha' : ∀ i : Fin t, a' i.castSucc = a i.castSucc := fun i => Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  have hl : a' (Fin.last t) = R := Function.update_self _ _ _
  have hsz : L85Flag.size a' (Finset.univ : Finset (Fin (t + 1))) = M := by
    unfold L85Flag.size
    rw [Fin.sum_univ_castSucc, hl, Finset.sum_congr rfl fun i _ => ha' i]; omega
  have hpos : ∀ i, 1 ≤ a' i := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hl]; omega
    · rw [ha']; exact hc.pos _ (Fin.castSucc_lt_last i).ne
  exact ⟨t, a', _, hpos, J.pack (hc.relast R) hsz hpos⟩
end Gen

/-- `R^j ∘ u` on the vertices as a permutation -/
theorem rot_bij (Q : CoxFactor) (j : ℕ) (u : Q.G) :
    (∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[j] (act Q.cs u v) ∈ verts (cpf Q.cs Q.chi)) ∧
      Set.InjOn (fun v => (Rx Q.chi)^[j] (act Q.cs u v)) (verts (cpf Q.cs Q.chi) : Set (CPFVtx Q.B)) := by
  have hk : ∀ (k : ℕ) (x : VQ Q), ((RP Q ^ k) x).1 = (Rx Q.chi)^[k] x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', Function.iterate_succ_apply', ← ih]; exact RP_val _
  have hv : ∀ v (hv : v ∈ verts (cpf Q.cs Q.chi)), ((RP Q ^ j * AP u) ⟨v, hv⟩).1 = (Rx Q.chi)^[j] (act Q.cs u v) := fun v hv => hk j (AP u ⟨v, hv⟩)
  refine ⟨fun v h => by rw [← hv v h]; exact ((RP Q ^ j * AP u) ⟨v, h⟩).2, fun v h w h' e => ?_⟩
  simp only at e
  rw [← hv v h, ← hv w h'] at e
  exact congrArg Subtype.val ((RP Q ^ j * AP u).injective (Subtype.ext e))

/-- a rotation row whose rotation is the identity on the vertices is an identity row -/
theorem row_trivial (Q : CoxFactor) (j : ℕ) (hj : Q.chi.order + 2 ∣ j) (u : Q.G) : SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) := by
  refine (row_iff (g := AP u) fun v hv => ?_).1 (row_id u)
  obtain ⟨k, rfl⟩ := hj
  have hp : ∀ w ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) * k] w = w := by
    intro w hw
    induction k with
    | zero => rfl
    | succ k ih => rw [mul_add, mul_one, Function.iterate_add_apply, F52.Shared.rx_period Q hw, ih]
  exact (hp _ (AP u ⟨v, hv⟩).2).symm

open TA DICTA in

theorem rowsA {n : ℕ} (hn : 0 < n) {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (j : ℕ) (u : W) :
    SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  classical
  let Q : CoxFactor := ⟨Fin n, CoxeterMatrix.A n, W, cs, χ, path_irreducible hn⟩
  have hord : χ.order = n + 1 := typeA_order χ hn
  by_cases hj : n + 3 ∣ j
  · exact row_trivial Q j (by change χ.order + 2 ∣ j; rw [hord]; exact hj) u
  have hM : 0 < (n + 3).gcd j := Nat.gcd_pos_of_pos_left _ (by omega)
  have hN : n + 3 = (n + 3).gcd j * ((n + 3) / (n + 3).gcd j) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hj1 : j = (n + 3).gcd j * (j / (n + 3).gcd j) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hco : Nat.Coprime (j / (n + 3).gcd j) ((n + 3) / (n + 3).gcd j) := (Nat.coprime_div_gcd_div_gcd hM).symm
  set M := (n + 3).gcd j with hMd
  set e := (n + 3) / M with hed
  set j' := j / M with hjd
  have he : 2 ≤ e := by
    by_contra h
    have h2 : e = 0 ∨ e = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 (not_le.1 h))
    rcases h2 with h2 | h2
    · rw [h2] at hN; omega
    · rw [h2, mul_one] at hN; exact hj (hN ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨q, hq⟩ := act_ex (cs := cs) u
  obtain ⟨b1, b2⟩ := rot_bij Q j u
  have hcop : IsCoprime (j' : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.2 hco
  obtain ⟨x, z, hxz⟩ := hcop
  have hit : ∀ (k : ℕ) (p : CPFVtx (Fin n)), p ∈ verts (cpf cs χ) → ∀ {x : ℤ} {L : ℕ} {S : Finset (Fin (n + 1))}, Sh χ p x L S → Sh χ ((Rx χ)^[k] p) (x + k) L S := by
    intro k
    induction k with
    | zero => intro p _ x L S h; simpa using h
    | succ k ih =>
      intro p hp x L S h
      rw [Function.iterate_succ_apply']
      have := sh_rx hn (F52.Shared.rx_iter_mem_verts Q k hp) (ih p hp h)
      convert this using 1; push_cast; ring
  have J := modelA (u := q) (ν := 1) (q' := 0) (T₁ := fun v => (Rx χ)^[j] (act cs u v)) (T₂ := id) (j' := (j' : ℤ)) χ hn hN hM he ⟨x, 0, z, by linear_combination hxz⟩ (Commute.one_right q)
    (fun p hp => ⟨b1 p hp, fun {x L S} h => by
      have h1 := hit j _ (AP (Q := Q) u ⟨p, hp⟩).2 (sh_act hn h hq)
      have h2 : ((M : ℤ) * j') = j := by exact_mod_cast hj1.symm
      rw [h2]; exact h1⟩) b2
    (fun p hp => ⟨hp, fun {x L S} h => by simpa using h⟩) (Set.injOn_id _)
  obtain ⟨t, a, Ψ, h1, P⟩ := J.rows (fun F _ => lt_of_le_of_lt (Finset.card_le_univ F) (by rw [Fintype.card_fin]; omega))
  have P' : Pack a (cpf cs χ) (fun s => s.image (fun v => (Rx χ)^[j] (act cs u v)) = s) Ψ := by
    refine ⟨P.ne, fun c hv ho s h2 h3 h4 => P.min c hv ho s h2 h3 ⟨h4, Finset.image_id⟩, P.inj, fun H hH => ⟨(P.face H hH).1, (P.face H hH).2.1⟩, fun σ hσ h4 => P.all σ hσ ⟨h4, Finset.image_id⟩⟩
  exact (P'.shell h1 he).1

end L85Row

/-! ### Folding by a diagram involution that keeps the colours -/

namespace L85Row

open F16 F18 HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the action on vectors -/
noncomputable abbrev rp (Q : CoxFactor) (w : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation Q.cs w
/-- the form -/
noncomputable abbrev fo (Q : CoxFactor) : LinearMap.BilinForm ℝ (Q.B →₀ ℝ) := F16.CoxeterMatrix.geometricForm Q.M
/-- the Coxeter element -/
noncomputable abbrev cx (Q : CoxFactor) : Q.G := Q.chi.prod true * Q.chi.prod false

/-- `δ` is a diagram involution of `Q` that keeps the colours and moves no node to a neighbour, `π` is the map of the nodes onto the
nodes of `Q'` with the orbits of `δ` as fibres, and the simple root `α_i` of `Q` projects to `sc i` times the simple root `α_(π i)` of `Q'` (`gram` is this rule for the forms). -/
structure Fold0 (Q Q' : CoxFactor) where
  δ : Equiv.Perm Q.B
  π : Q.B → Q'.B
  sc : Q.B → ℝ
  col : IsColDiag Q δ
  inv : ∀ i, δ (δ i) = i
  orth : ∀ i, δ i ≠ i → Q.M i (δ i) = 2
  fib : ∀ i j, π j = π i ↔ (j = i ∨ j = δ i)
  surj : Function.Surjective π
  colr : ∀ i, Q'.chi.colour (π i) = Q.chi.colour i
  scpos : ∀ i, 0 < sc i
  scd : ∀ i, sc (δ i) = sc i
  gram : ∀ (k : Q'.B) (j : Q.B), sc j * fo Q' (simpleRoot k) (simpleRoot (π j)) = ∑ i ∈ Finset.univ.filter (fun i => π i = k), sc i * fo Q (simpleRoot i) (simpleRoot j)

namespace Fold0

variable {Q Q' : CoxFactor} (Φ : Fold0 Q Q')

/-- the projection -/
noncomputable def P : (Q.B →₀ ℝ) →ₗ[ℝ] (Q'.B →₀ ℝ) := Finsupp.linearCombination ℝ fun i => Φ.sc i • simpleRoot (Φ.π i)
/-- the diagram involution on vectors -/
noncomputable def D : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Φ.δ

theorem P_simple (i : Q.B) : Φ.P (simpleRoot i) = Φ.sc i • simpleRoot (Φ.π i) := by simp [P, simpleRoot]
theorem D_simple (i : Q.B) : Φ.D (simpleRoot i) = simpleRoot (Φ.δ i) := by simp [D, simpleRoot, Finsupp.mapDomain_single]
theorem D_map (v : Q.B →₀ ℝ) : Φ.D v = Finsupp.mapDomain Φ.δ v := rfl

/-- linear maps that agree on the simple roots -/
theorem lin_ext {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : (Q.B →₀ ℝ) →ₗ[ℝ] E} (h : ∀ i, f (simpleRoot i) = g (simpleRoot i)) : f = g :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)

theorem piδ (i : Q.B) : Φ.π (Φ.δ i) = Φ.π i := (Φ.fib i (Φ.δ i)).2 (.inr rfl)

theorem D_D (v : Q.B →₀ ℝ) : Φ.D (Φ.D v) = v := by
  have : Φ.D ∘ₗ Φ.D = LinearMap.id := lin_ext fun i => by simp [D_simple, Φ.inv]
  exact LinearMap.congr_fun this v

theorem P_D (v : Q.B →₀ ℝ) : Φ.P (Φ.D v) = Φ.P v := by
  have : Φ.P ∘ₗ Φ.D = Φ.P := lin_ext fun i => by simp only [LinearMap.comp_apply, D_simple, P_simple, Φ.scd, Φ.piδ]
  exact LinearMap.congr_fun this v

theorem D_apply (v : Q.B →₀ ℝ) (i : Q.B) : Φ.D v i = v (Φ.δ i) := by
  rw [D_map, Finsupp.mapDomain_equiv_apply]
  congr 1; rw [Equiv.symm_apply_eq, Φ.inv]

theorem P_apply (v : Q.B →₀ ℝ) (k : Q'.B) : Φ.P v k = ∑ i ∈ Finset.univ.filter (fun i => Φ.π i = k), Φ.sc i * v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply]; ring
  | single j r =>
    have H : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
    rw [H, map_smul, P_simple, Finsupp.smul_apply, Finsupp.smul_apply]
    simp only [simpleRoot, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> ring

/-- on a fibre a sum of equal terms -/
theorem fib_sum (f : Q.B → ℝ) (hf : ∀ i, f (Φ.δ i) = f i) (i : Q.B) : ∑ j ∈ Finset.univ.filter (fun j => Φ.π j = Φ.π i), f j = (Finset.univ.filter (fun j => Φ.π j = Φ.π i)).card * f i := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases (Φ.fib i j).1 (Finset.mem_filter.1 hj).2 with rfl | rfl
  · rfl
  · exact hf i

theorem fib_pos (i : Q.B) : (0 : ℝ) < (Finset.univ.filter (fun j => Φ.π j = Φ.π i)).card := by
  exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)

/-- the projection is injective on the vectors that the involution fixes -/
theorem P_inj {v w : Q.B →₀ ℝ} (hv : Φ.D v = v) (hw : Φ.D w = w) (h : Φ.P v = Φ.P w) : v = w := by
  ext i
  have h1 := DFunLike.congr_fun h (Φ.π i)
  have hv' : ∀ i, v (Φ.δ i) = v i := fun i => by rw [← Φ.D_apply, hv]
  have hw' : ∀ i, w (Φ.δ i) = w i := fun i => by rw [← Φ.D_apply, hw]
  rw [P_apply, P_apply, Φ.fib_sum _ (fun i => by rw [Φ.scd, hv']), Φ.fib_sum _ (fun i => by rw [Φ.scd, hw'])] at h1
  exact mul_left_cancel₀ (Φ.scpos i).ne' (mul_left_cancel₀ (Φ.fib_pos i).ne' h1)

theorem form_P (k : Q'.B) (v : Q.B →₀ ℝ) : fo Q' (simpleRoot k) (Φ.P v) = ∑ i ∈ Finset.univ.filter (fun i => Φ.π i = k), Φ.sc i * fo Q (simpleRoot i) v := by
  have : (fo Q' (simpleRoot k)) ∘ₗ Φ.P = ∑ i ∈ Finset.univ.filter (fun i => Φ.π i = k), Φ.sc i • fo Q (simpleRoot i) := lin_ext fun j => by
    rw [LinearMap.comp_apply, P_simple, map_smul, smul_eq_mul, Φ.gram, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul]
  have h := LinearMap.congr_fun this v
  rw [LinearMap.comp_apply, LinearMap.sum_apply] at h
  rw [h]; exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul]

theorem form_D (i : Q.B) (v : Q.B →₀ ℝ) : fo Q (simpleRoot (Φ.δ i)) (Φ.D v) = fo Q (simpleRoot i) v := by
  have : (fo Q (simpleRoot (Φ.δ i))) ∘ₗ Φ.D = fo Q (simpleRoot i) := lin_ext fun j => by
    rw [LinearMap.comp_apply, D_simple]
    unfold fo; rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, Φ.col.1]
  exact LinearMap.congr_fun this v

/-- the walls of a vector that the involution fixes -/
theorem form_fix {v : Q.B →₀ ℝ} (hv : Φ.D v = v) (i : Q.B) : fo Q' (simpleRoot (Φ.π i)) (Φ.P v) = (Finset.univ.filter (fun j => Φ.π j = Φ.π i)).card * (Φ.sc i * fo Q (simpleRoot i) v) := by
  rw [form_P]
  refine Φ.fib_sum (fun i => Φ.sc i * fo Q (simpleRoot i) v) (fun i => ?_) i
  have := Φ.form_D i v
  rw [hv] at this
  rw [Φ.scd, this]

theorem P_prod (b : Bool) (v : Q.B →₀ ℝ) : Φ.P (rp Q (Q.chi.prod b) v) = rp Q' (Q'.chi.prod b) (Φ.P v) := by
  unfold rp
  rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply, map_sub, map_sum]
  congr 1
  have h1 : ∀ k : Q'.B, (2 * F16.CoxeterMatrix.geometricForm Q'.M (simpleRoot k) (Φ.P v)) • (simpleRoot k : Q'.B →₀ ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i => Φ.π i = k), Φ.P ((2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v) • simpleRoot i) := by
    intro k
    rw [Φ.form_P k v, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, P_simple, (Finset.mem_filter.1 hi).2, smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h; exact ⟨Φ.π i, by rw [Φ.colr]; exact h, rfl⟩
    · rintro ⟨k, h, rfl⟩; rwa [Φ.colr] at h
  · intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i h h'
    exact hkk' ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2)

theorem P_cox (v : Q.B →₀ ℝ) : Φ.P (rp Q (cx Q) v) = rp Q' (cx Q') (Φ.P v) := by
  unfold cx rp
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  rw [Φ.P_prod true, Φ.P_prod false]

theorem D_cox (v : Q.B →₀ ℝ) : Φ.D (rp Q (cx Q) v) = rp Q (cx Q) (Φ.D v) := by
  have h := (F20.lemma0_comm Q.cs (F20.Glue.ofF16 Q.chi) Φ.δ Φ.col.1 Φ.col.2).2.1 v
  rwa [HXRF.U01Aux.thetaV_eq_dlin, HXRF.U01Aux.thetaV_eq_dlin] at h

theorem P_xv {a : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} {r : ℝ} (h : Φ.P a = r • b) : Φ.P (xv Q.chi a) = r • xv Q'.chi b := by
  have h1 := F44.Bridge.xv_sub Q.cs Q.chi a
  have h2 := F44.Bridge.xv_sub Q'.cs Q'.chi b
  have h3 : xv Q'.chi (r • b) = r • xv Q'.chi b := by
    rw [F44.Bridge.xv_eq_iff, map_smul, ← smul_sub, h2]
  rw [← h3, ← h]
  symm
  rw [F44.Bridge.xv_eq_iff]
  have := Φ.P_cox (xv Q.chi a)
  unfold rp cx at this
  rw [← this, ← map_sub, h1]

theorem D_xv (a : Q.B →₀ ℝ) : Φ.D (xv Q.chi a) = xv Q.chi (Φ.D a) := (F47.diag_cpf Q.cs Q.chi Φ.δ Φ.col.1 Φ.col.2).1 a

theorem D_rphi (a : Q.B →₀ ℝ) : Φ.D (Rphi Q.chi a) = Rphi Q.chi (Φ.D a) := by
  have h := ((F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) Φ.δ Φ.col.1 Φ.col.2).2.2.2 a).2.1
  rwa [HXRF.U01Aux.thetaV_eq_dlin, HXRF.U01Aux.thetaV_eq_dlin] at h

/-! ### lifts of group elements -/

/-- the elements that commute with the involution -/
def Cm (u : Q.G) : Prop := ∀ v, Φ.D (rp Q u v) = rp Q u (Φ.D v)

/-- `u` lies above `w` -/
def Ab (u : Q.G) (w : Q'.G) : Prop := Φ.Cm u ∧ ∀ v, Φ.P (rp Q u v) = rp Q' w (Φ.P v)

theorem rp_mul (u u' : Q.G) (v : Q.B →₀ ℝ) : rp Q (u * u') v = rp Q u (rp Q u' v) := by unfold rp; rw [map_mul]; rfl
theorem rp_inv (u : Q.G) (v : Q.B →₀ ℝ) : rp Q u⁻¹ (rp Q u v) = v := by
  have := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs u⁻¹ v
  rwa [inv_inv] at this
theorem rp_inv' (u : Q.G) (v : Q.B →₀ ℝ) : rp Q u (rp Q u⁻¹ v) = v := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs u v
theorem rp_one (v : Q.B →₀ ℝ) : rp Q 1 v = v := by unfold rp; rw [map_one]; rfl

theorem ab_mul {u u' : Q.G} {w w' : Q'.G} (h : Φ.Ab u w) (h' : Φ.Ab u' w') : Φ.Ab (u * u') (w * w') :=
  ⟨fun v => by rw [rp_mul, h.1, h'.1, rp_mul], fun v => by rw [rp_mul, h.2, h'.2, rp_mul]⟩
theorem ab_inv {u : Q.G} {w : Q'.G} (h : Φ.Ab u w) : Φ.Ab u⁻¹ w⁻¹ := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have := h.1 (rp Q u⁻¹ v)
    rw [rp_inv'] at this
    rw [this, rp_inv]
  · have := h.2 (rp Q u⁻¹ v)
    rw [rp_inv'] at this
    rw [this, rp_inv]
theorem ab_one : Φ.Ab 1 1 := ⟨fun v => by rw [rp_one, rp_one], fun v => by rw [rp_one, rp_one]⟩

theorem ab_simple (i : Q.B) : ∃ u, Φ.Ab u (Q'.cs.simple (Φ.π i)) := by
  have rs : ∀ (i : Q.B) v, rp Q (Q.cs.simple i) v = v - (2 * fo Q (simpleRoot i) v) • simpleRoot i := fun i v => F16.Glue.geometricRepresentation_simple_apply Q.cs i v
  have rs' : ∀ k v, rp Q' (Q'.cs.simple k) v = v - (2 * fo Q' (simpleRoot k) v) • simpleRoot k := fun k v => F16.Glue.geometricRepresentation_simple_apply Q'.cs k v
  by_cases h : Φ.δ i = i
  · refine ⟨Q.cs.simple i, fun v => ?_, fun v => ?_⟩
    · rw [rs, rs, map_sub, map_smul, D_simple, h]
      have := Φ.form_D i v; rw [h] at this; rw [this]
    · have hf : Finset.univ.filter (fun j => Φ.π j = Φ.π i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; rw [Φ.fib, h, or_self]
      rw [rs, rs', map_sub, map_smul, P_simple, form_P, hf, Finset.sum_singleton, smul_smul]; congr 2; ring
  · have ho : fo Q (simpleRoot i) (simpleRoot (Φ.δ i)) = 0 := by
      unfold fo; rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, Φ.orth i h]; simp
    have key : ∀ v, rp Q (Q.cs.simple i * Q.cs.simple (Φ.δ i)) v = v - (2 * fo Q (simpleRoot (Φ.δ i)) v) • simpleRoot (Φ.δ i) - (2 * fo Q (simpleRoot i) v) • simpleRoot i := by
      intro v; rw [rp_mul, rs, rs, map_sub, map_smul, ho, smul_zero, sub_zero]
    refine ⟨Q.cs.simple i * Q.cs.simple (Φ.δ i), fun v => ?_, fun v => ?_⟩
    · rw [key, key, map_sub, map_sub, map_smul, map_smul, D_simple, D_simple, Φ.inv]
      have h1 := Φ.form_D i v
      have h2 := Φ.form_D (Φ.δ i) v; rw [Φ.inv] at h2
      rw [h1, h2]; abel
    · have hf : Finset.univ.filter (fun j => Φ.π j = Φ.π i) = {i, Φ.δ i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; rw [Φ.fib]
      rw [key, rs', map_sub, map_sub, map_smul, map_smul, P_simple, P_simple, form_P, hf, Finset.sum_pair (Ne.symm h), Φ.piδ, Φ.scd, smul_smul, smul_smul, sub_sub, ← add_smul]
      congr 2; ring

/-- each group element of the folded system has a lift -/
theorem ab_ex (w : Q'.G) : ∃ u, Φ.Ab u w := by
  refine Q'.cs.simple_induction (p := fun w => ∃ u, Φ.Ab u w) w (fun k => ?_) ⟨1, Φ.ab_one⟩ (fun w w' h h' => ?_)
  · obtain ⟨i, rfl⟩ := Φ.surj k; exact Φ.ab_simple i
  · obtain ⟨u, hu⟩ := h; obtain ⟨u', hu'⟩ := h'; exact ⟨_, Φ.ab_mul hu hu'⟩

end Fold0

/-! ### the Coxeter numbers of a fold are equal -/

namespace Fold0
variable {Q Q' : CoxFactor} (Φ : Fold0 Q Q')

theorem P_surj : Function.Surjective Φ.P := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg => obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, map_add _ _ _⟩
  | single k r =>
    obtain ⟨i, rfl⟩ := Φ.surj k
    refine ⟨(r / Φ.sc i) • simpleRoot i, ?_⟩
    rw [map_smul, P_simple, smul_smul, div_mul_cancel₀ _ (Φ.scpos i).ne']; simp [simpleRoot]

theorem ab_cox0 (k : ℕ) : Φ.Ab (cx Q ^ k) (cx Q' ^ k) := by
  induction k with
  | zero => simpa using Φ.ab_one
  | succ k ih => rw [pow_succ, pow_succ]; exact Φ.ab_mul ih ⟨Φ.D_cox, Φ.P_cox⟩

include Φ in
theorem order_eq : Q'.chi.order = Q.chi.order := by
  classical
  apply Nat.dvd_antisymm
  · refine orderOf_dvd_of_pow_eq_one ?_
    apply F16.Glue.geometricRepresentation_injective Q'.cs
    apply LinearMap.ext; intro v
    obtain ⟨v, rfl⟩ := Φ.P_surj v
    have h1 := (Φ.ab_cox0 Q.chi.order).2 v
    have h2 : cx Q ^ Q.chi.order = 1 := pow_orderOf_eq_one _
    rw [h2, rp_one] at h1
    change rp Q' (cx Q' ^ Q.chi.order) (Φ.P v) = rp Q' 1 (Φ.P v)
    rw [← h1, rp_one]
  · refine orderOf_dvd_of_pow_eq_one ?_
    change cx Q ^ Q'.chi.order = 1
    obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
    let v0 := ∑ i, ω i
    have h0 : ∀ j, fo Q (simpleRoot j) v0 = 1 := by
      intro j; simp only [v0]; rw [map_sum, Finset.sum_congr rfl fun i _ => hω i j]; simp
    have hD : Φ.D (v0 + Φ.D v0) = v0 + Φ.D v0 := by rw [map_add, D_D, add_comm]
    have hpos : ∀ j, fo Q (simpleRoot j) (v0 + Φ.D v0) = 2 := by
      intro j
      have := Φ.form_D (Φ.δ j) v0
      rw [Φ.inv, h0] at this
      rw [map_add, h0, this]; norm_num
    have hc := Φ.ab_cox0 Q'.chi.order
    have hfix : rp Q (cx Q ^ Q'.chi.order) (v0 + Φ.D v0) = v0 + Φ.D v0 := by
      refine Φ.P_inj (by rw [hc.1, hD]) hD ?_
      have h2 : cx Q' ^ Q'.chi.order = 1 := pow_orderOf_eq_one _
      rw [hc.2, h2, rp_one]
    refine F8.eq_one_of_mem_openChamber Q.cs (x := v0 + Φ.D v0) (fun i => ?_) (fun i => ?_)
    · change 0 < fo Q (simpleRoot i) _; rw [hpos]; norm_num
    · change 0 < fo Q (simpleRoot i) (rp Q (cx Q ^ Q'.chi.order) _); rw [hfix, hpos]; norm_num
end Fold0

/-- a fold with the equality of the Coxeter numbers (which always holds, `Fold0.order_eq`) -/
structure Fold (Q Q' : CoxFactor) extends Fold0 Q Q' where
  ord : Q'.chi.order = Q.chi.order

/-- each fold has it -/
def Fold0.up {Q Q' : CoxFactor} (Φ : Fold0 Q Q') : Fold Q Q' := { Φ with ord := Φ.order_eq }

end L85Row

/-! ### Folding: the labels -/

namespace L85Row

open F16 F18 HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section One
variable (Q : CoxFactor)

theorem levL : F47.LevelsL1 Q.chi := F44.levels_L1 Q

/-- the level of a negative simple root -/
noncomputable def l0 (i : Q.B) : ℕ := if Q.chi.colour i = false then 0 else Q.chi.order + 1

theorem l0_lev (i : Q.B) : (-simpleRoot i : Q.B →₀ ℝ) ∈ lev Q.chi (l0 Q i) := by
  unfold l0
  split_ifs with h
  · exact (F44.Bridge.mem_lev_zero Q.chi _).2 ⟨i, h, rfl⟩
  · rw [(F47.Shared.top_levels Q.cs Q.chi (levL Q)).2]; exact ⟨i, by simpa using h, rfl⟩

theorem l0_le (i : Q.B) : l0 Q i ≤ Q.chi.order + 1 := by unfold l0; split_ifs <;> omega

/-- the label `R^m(-α_i)` -/
noncomputable def lbl (m : ℕ) (i : Q.B) : Q.B →₀ ℝ := (Rphi Q.chi)^[m] (-simpleRoot i)

theorem lbl_lev (m : ℕ) (i : Q.B) : lbl Q m i ∈ lev Q.chi ((l0 Q i + 2 * m) % (Q.chi.order + 2)) :=
  F47.Shared.lev_iterate Q.cs Q.chi (levL Q) (l0_le Q i) (l0_lev Q i) m

theorem lbl_mem (m : ℕ) (i : Q.B) : lbl Q m i ∈ aPos Q.cs :=
  (levL Q).1 _ (by have := Nat.mod_lt (l0 Q i + 2 * m) (show 0 < Q.chi.order + 2 by omega); omega) (lbl_lev Q m i)

theorem lbl_succ (m : ℕ) (i : Q.B) : lbl Q (m + 1) i = Rphi Q.chi (lbl Q m i) := Function.iterate_succ_apply' _ _ _

/-- one step of the rotation on labels -/
theorem lbl_step (m : ℕ) (i : Q.B) : lbl Q (m + 1) i = if (l0 Q i + 2 * m) % (Q.chi.order + 2) < Q.chi.order then rp Q (cx Q) (lbl Q m i) else -lbl Q m i := by
  rw [lbl_succ]
  have h := lbl_lev Q m i
  have hlt := Nat.mod_lt (l0 Q i + 2 * m) (show 0 < Q.chi.order + 2 by omega)
  split_ifs with hc
  · exact F47.Shared.rphi_low Q.cs Q.chi (levL Q) hc h
  · refine F47.Shared.rphi_top Q.cs Q.chi (levL Q) ?_
    rcases (show (l0 Q i + 2 * m) % (Q.chi.order + 2) = Q.chi.order ∨ (l0 Q i + 2 * m) % (Q.chi.order + 2) = Q.chi.order + 1 by omega) with e | e
    · left; rwa [e] at h
    · right; rwa [e] at h

/-- every label is some `R^m(-α_i)` -/
theorem lbl_ex {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : ∃ m i, a = lbl Q m i := by
  obtain ⟨k, ⟨_, hk⟩, _⟩ := (levL Q).2.1 a ha
  unfold lev at hk
  split_ifs at hk with h
  · obtain ⟨x, ⟨j, _, rfl⟩, rfl⟩ := hk; exact ⟨_, j, rfl⟩
  · obtain ⟨x, ⟨j, hj, rfl⟩, rfl⟩ := hk
    refine ⟨k / 2 + 1, j, ?_⟩
    unfold lbl
    rw [Function.iterate_succ_apply, F47.Shared.rphi_neg_simpleRoot_black Q.chi hj]

theorem rphi_mem {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (m : ℕ) : (Rphi Q.chi)^[m] a ∈ aPos Q.cs := by
  obtain ⟨k, i, rfl⟩ := lbl_ex Q ha
  have := lbl_mem Q (m + k) i
  unfold lbl at this ⊢
  rwa [Function.iterate_add_apply] at this

theorem rphi_surj (m : ℕ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : ∃ b ∈ aPos Q.cs, (Rphi Q.chi)^[m] b = a := by
  induction m with
  | zero => exact ⟨a, ha, rfl⟩
  | succ m ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    obtain ⟨b', hb', rfl⟩ := (F44.Bridge.rphi_bijOn Q.cs Q.chi).surjOn hb
    exact ⟨b', hb', Function.iterate_succ_apply _ _ _⟩

theorem rphi_inj (m : ℕ) {a b : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs) (h : (Rphi Q.chi)^[m] a = (Rphi Q.chi)^[m] b) : a = b := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih ((F44.Bridge.rphi_bijOn Q.cs Q.chi).injOn (rphi_mem Q ha m) (rphi_mem Q hb m) h)

/-- compatibility is invariant under the powers of the rotation -/
theorem compat_iter (m : ℕ) {a b : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs) :
    Compat Q.chi ((Rphi Q.chi)^[m] a) ((Rphi Q.chi)^[m] b) ↔ Compat Q.chi a b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases h : (Rphi Q.chi)^[m] a = (Rphi Q.chi)^[m] b
    · have := rphi_inj Q m ha hb h
      subst this
      exact iff_of_false (F44.Bridge.not_compat_self Q.cs Q.irr Q.chi _) (F44.Bridge.not_compat_self Q.cs Q.irr Q.chi _)
    · exact (F44.Bridge.compat_rphi Q.cs Q.irr Q.chi (rphi_mem Q ha m) (rphi_mem Q hb m) h).trans ih

/-- compatibility with a negative simple root -/
theorem compat_neg {i : Q.B} {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) : Compat Q.chi (-simpleRoot i) b ↔ b i = 0 := by
  rcases (F44.Bridge.mem_aPos Q.cs b).1 hb with h | ⟨j, rfl⟩
  · exact F44.Bridge.compat_neg_simpleRoot Q.cs Q.irr Q.chi i h
  · by_cases hij : i = j
    · subst hij
      refine iff_of_false (F44.Bridge.not_compat_self Q.cs Q.irr Q.chi _) ?_
      simp [simpleRoot]
    · refine iff_of_true (F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi hij) ?_
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hij]

/-- a label has length one -/
theorem unit_label {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : fo Q a a = 1 := by
  rcases (F44.Bridge.mem_aPos Q.cs a).1 ha with h | ⟨j, rfl⟩
  · obtain ⟨w, i, rfl⟩ := h.1
    exact (F16.Glue.geometricForm_geometricRepresentation Q.cs w _ _).trans (F16.Glue.geometricForm_simpleRoot_self i)
  · unfold fo; rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]; exact F16.Glue.geometricForm_simpleRoot_self _

theorem unit_uniq {a b : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r • a = s • b) : a = b ∧ r = s := by
  have h1 : fo Q (r • a) (r • a) = r * r := by rw [map_smul, map_smul, LinearMap.smul_apply, unit_label Q ha]; simp
  have h2 : fo Q (s • b) (s • b) = s * s := by rw [map_smul, map_smul, LinearMap.smul_apply, unit_label Q hb]; simp
  rw [h, h2] at h1
  have h3 : r = s := by nlinarith
  subst h3
  exact ⟨smul_right_injective _ hr.ne' h, rfl⟩
end One

namespace Fold

open Fold0

variable {Q Q' : CoxFactor} (Φ : Fold Q Q')

theorem l0_eq (i : Q.B) : l0 Q' (Φ.π i) = l0 Q i := by unfold l0; rw [Φ.colr, Φ.ord]

/-- **the labels fold** -/
theorem P_lbl (m : ℕ) (i : Q.B) : Φ.P (lbl Q m i) = Φ.sc i • lbl Q' m (Φ.π i) := by
  induction m with
  | zero => change Φ.P (-simpleRoot i) = Φ.sc i • (-simpleRoot (Φ.π i)); rw [map_neg, P_simple, smul_neg]
  | succ m ih =>
    rw [lbl_step, lbl_step, Φ.l0_eq, Φ.ord]
    split_ifs
    · rw [Φ.P_cox, ih, map_smul]
    · rw [map_neg, ih, smul_neg]

theorem D_lbl (m : ℕ) (i : Q.B) : Φ.D (lbl Q m i) = lbl Q m (Φ.δ i) := by
  induction m with
  | zero => change Φ.D (-simpleRoot i) = -simpleRoot (Φ.δ i); rw [map_neg, D_simple]
  | succ m ih => rw [lbl_succ, lbl_succ, D_rphi, ih]

/-- `a` lies above `b` -/
def La (a : Q.B →₀ ℝ) (b : Q'.B →₀ ℝ) : Prop := ∃ m i, a = lbl Q m i ∧ b = lbl Q' m (Φ.π i)

theorem la_mem {a : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} (h : Φ.La a b) : a ∈ aPos Q.cs ∧ b ∈ aPos Q'.cs := by
  obtain ⟨m, i, rfl, rfl⟩ := h; exact ⟨lbl_mem Q m i, lbl_mem Q' m _⟩

theorem la_up {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : ∃ b, Φ.La a b := by
  obtain ⟨m, i, rfl⟩ := lbl_ex Q ha; exact ⟨_, m, i, rfl, rfl⟩

theorem la_down {b : Q'.B →₀ ℝ} (hb : b ∈ aPos Q'.cs) : ∃ a, Φ.La a b := by
  obtain ⟨m, k, rfl⟩ := lbl_ex Q' hb
  obtain ⟨i, rfl⟩ := Φ.surj k; exact ⟨_, m, i, rfl, rfl⟩

theorem la_P {a : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} (h : Φ.La a b) : ∃ r : ℝ, 0 < r ∧ Φ.P a = r • b := by
  obtain ⟨m, i, rfl, rfl⟩ := h; exact ⟨_, Φ.scpos i, Φ.P_lbl m i⟩

theorem la_D {a : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} (h : Φ.La a b) : Φ.La (Φ.D a) b := by
  obtain ⟨m, i, rfl, rfl⟩ := h; exact ⟨m, Φ.δ i, Φ.D_lbl m i, by rw [Φ.piδ]⟩

theorem la_R {a : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} (h : Φ.La a b) : Φ.La (Rphi Q.chi a) (Rphi Q'.chi b) := by
  obtain ⟨m, i, rfl, rfl⟩ := h; exact ⟨m + 1, i, (lbl_succ Q m i).symm, (lbl_succ Q' m _).symm⟩

theorem la_fun {a : Q.B →₀ ℝ} {b b' : Q'.B →₀ ℝ} (h : Φ.La a b) (h' : Φ.La a b') : b = b' := by
  obtain ⟨r, hr, h1⟩ := Φ.la_P h
  obtain ⟨r', hr', h2⟩ := Φ.la_P h'
  exact (unit_uniq Q' (Φ.la_mem h).2 (Φ.la_mem h').2 hr hr' (h1.symm.trans h2)).1

/-- a label above a negative simple root is a negative simple root -/
theorem la_neg {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {k : Q'.B} {r : ℝ} (hr : 0 < r) (h : Φ.P a = r • -simpleRoot k) : ∃ i, Φ.π i = k ∧ a = -simpleRoot i := by
  rcases (F44.Bridge.mem_aPos Q.cs a).1 ha with h1 | ⟨i, rfl⟩
  · exfalso
    have h2 := DFunLike.congr_fun h k
    rw [P_apply] at h2
    have h3 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => Φ.π i = k), Φ.sc i * a i := Finset.sum_nonneg fun i _ => mul_nonneg (Φ.scpos i).le (h1.2 i)
    rw [h2] at h3
    simp [simpleRoot] at h3
    linarith
  · refine ⟨i, ?_, rfl⟩
    rw [map_neg, P_simple, smul_neg, neg_inj] at h
    have := DFunLike.congr_fun h k
    simp only [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_true] at this
    by_contra hne
    rw [ite_eq_right hne] at this; linarith

theorem la_inj {a a' : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} (h : Φ.La a b) (h' : Φ.La a' b) : a' = a ∨ a' = Φ.D a := by
  have key : ∀ {m m' : ℕ} {i i' : Q.B}, m' ≤ m → lbl Q' m (Φ.π i) = lbl Q' m' (Φ.π i') → lbl Q m' i' = lbl Q m i ∨ lbl Q m' i' = Φ.D (lbl Q m i) := by
    intro m m' i i' hle he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e1 : ∀ (Q : CoxFactor) (j : Q.B), lbl Q (m' + d) j = (Rphi Q.chi)^[m'] (lbl Q d j) := fun Q j => Function.iterate_add_apply _ _ _ _
    have e2 : lbl Q' d (Φ.π i) = -simpleRoot (Φ.π i') := by
      refine rphi_inj Q' m' (lbl_mem Q' d _) (lbl_mem Q' 0 (Φ.π i')) ?_
      rw [← e1]; exact he
    have e3 := Φ.P_lbl d i
    rw [e2] at e3
    obtain ⟨i2, h2, h3⟩ := Φ.la_neg (lbl_mem Q d i) (Φ.scpos i) e3
    have e4 : lbl Q (m' + d) i = lbl Q m' i2 := by rw [e1, h3]; rfl
    rw [e4, D_lbl]
    rcases (Φ.fib i2 i').1 h2.symm with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨m, i, rfl, rfl⟩ := h
  obtain ⟨m', i', rfl, h2⟩ := h'
  rcases le_total m' m with hle | hle
  · exact key hle h2
  · rcases key hle h2.symm with h3 | h3
    · exact .inl h3.symm
    · right; rw [h3, D_D]

/-- the coefficient test folds -/
theorem coef_zero {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (i : Q.B) : Φ.P a (Φ.π i) = 0 ↔ a i = 0 ∧ a (Φ.δ i) = 0 := by
  rw [P_apply]
  constructor
  · intro h
    have hs : ∀ j, Φ.π j = Φ.π i → a j = 0 := by
      rcases (F44.Bridge.mem_aPos Q.cs a).1 ha with h1 | ⟨l, rfl⟩
      · intro j hj
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (Φ.scpos i).le (h1.2 i))).1 h j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
        exact (mul_eq_zero.1 this).resolve_left (Φ.scpos j).ne'
      · have hn : ∀ i, (0 : ℝ) ≤ Φ.sc i * (simpleRoot l : Q.B →₀ ℝ) i := fun i => mul_nonneg (Φ.scpos i).le (by simp only [simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num)
        have h' : ∑ i_1 ∈ Finset.univ.filter (fun j => Φ.π j = Φ.π i), Φ.sc i_1 * (simpleRoot l : Q.B →₀ ℝ) i_1 = 0 := by
          rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]; exact Finset.sum_congr rfl fun j _ => by simp
        intro j hj
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).1 h' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
        have := (mul_eq_zero.1 this).resolve_left (Φ.scpos j).ne'
        simp [this]
    exact ⟨hs i rfl, hs _ (Φ.piδ i)⟩
  · rintro ⟨h1, h2⟩
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases (Φ.fib i j).1 (Finset.mem_filter.1 hj).2 with rfl | rfl
    · rw [h1, mul_zero]
    · rw [h2, mul_zero]

theorem la_iter {a : Q.B →₀ ℝ} {b : Q'.B →₀ ℝ} (h : Φ.La a b) (m : ℕ) : Φ.La ((Rphi Q.chi)^[m] a) ((Rphi Q'.chi)^[m] b) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact Φ.la_R ih

theorem D_iter (m : ℕ) (a : Q.B →₀ ℝ) : Φ.D ((Rphi Q.chi)^[m] a) = (Rphi Q.chi)^[m] (Φ.D a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', D_rphi, ih]

/-- **compatibility folds** -/
theorem la_compat {a a2 : Q.B →₀ ℝ} {b b2 : Q'.B →₀ ℝ} (h : Φ.La a b) (h2 : Φ.La a2 b2) : Compat Q'.chi b b2 ↔ Compat Q.chi a a2 ∧ Compat Q.chi a (Φ.D a2) := by
  obtain ⟨m, i, rfl, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := rphi_surj Q m (Φ.la_mem h2).1
  obtain ⟨y', hyy⟩ := Φ.la_up hy
  have e := Φ.la_fun h2 (Φ.la_iter hyy m)
  subst e
  have m1 := (Φ.la_mem (Φ.la_D hyy)).1
  rw [Φ.D_iter]
  unfold lbl
  rw [compat_iter Q' m (F44.Vert.neg_simpleRoot_mem_aPos Q'.cs (Φ.π i)) (Φ.la_mem hyy).2, compat_iter Q m (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) hy,
    compat_iter Q m (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) m1, compat_neg Q' (Φ.la_mem hyy).2, compat_neg Q hy, compat_neg Q m1, D_apply]
  obtain ⟨r, hr, h4⟩ := Φ.la_P hyy
  rw [← Φ.coef_zero hy i, h4, Finsupp.smul_apply, smul_eq_zero]
  exact ⟨fun h => .inr h, fun h => h.resolve_left hr.ne'⟩

/-- a label and its image under the involution are equal or compatible -/
theorem la_self {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hne : a ≠ Φ.D a) : Compat Q.chi a (Φ.D a) := by
  obtain ⟨m, i, rfl⟩ := lbl_ex Q ha
  rw [D_lbl] at hne ⊢
  unfold lbl
  rw [compat_iter Q m (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) (F44.Vert.neg_simpleRoot_mem_aPos Q.cs (Φ.δ i))]
  refine F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi fun h => hne ?_
  rw [← h]

end Fold
end L85Row

/-! ### Folding: the common group element -/

namespace L85Row

open F16 F18 HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

open Fold0 (rp_mul rp_inv rp_inv' rp_one)

section One
variable (Q : CoxFactor)

theorem xv_neg (a : Q.B →₀ ℝ) : xv Q.chi (-a) = -xv Q.chi a := by
  rw [F44.Bridge.xv_eq_iff, map_neg, ← neg_sub', neg_inj]
  exact F44.Bridge.xv_sub Q.cs Q.chi a

theorem xv_cox (a : Q.B →₀ ℝ) : xv Q.chi (rp Q (cx Q) a) = rp Q (cx Q) (xv Q.chi a) := by
  rw [F44.Bridge.xv_eq_iff]
  have h := F44.Bridge.xv_sub Q.cs Q.chi a
  change rp Q (cx Q) (xv Q.chi a) - rp Q (cx Q) (rp Q (cx Q) (xv Q.chi a)) = _
  rw [← map_sub]; exact congrArg _ h

/-- the points of the labels `R^m(-α_j)`, `j` of one colour, are moved together -/
theorem xv_lbl (i : Q.B) (m : ℕ) : ∃ (w : Q.G) (ε : ℝ), ε ≠ 0 ∧ ∀ j, Q.chi.colour j = Q.chi.colour i → xv Q.chi (lbl Q m j) = ε • rp Q w (xv Q.chi (-simpleRoot j)) := by
  induction m with
  | zero => exact ⟨1, 1, one_ne_zero, fun j _ => by rw [rp_one, one_smul]; rfl⟩
  | succ m ih =>
    obtain ⟨w, ε, hε, h⟩ := ih
    have hl : ∀ j, Q.chi.colour j = Q.chi.colour i → l0 Q j = l0 Q i := fun j hj => by unfold l0; rw [hj]
    by_cases hc : (l0 Q i + 2 * m) % (Q.chi.order + 2) < Q.chi.order
    · refine ⟨cx Q * w, ε, hε, fun j hj => ?_⟩
      rw [lbl_step, hl j hj, ite_eq_left hc, xv_cox, h j hj, map_smul, rp_mul (cx Q) w]
    · refine ⟨w, -ε, neg_ne_zero.2 hε, fun j hj => ?_⟩
      rw [lbl_step, hl j hj, ite_eq_right hc, xv_neg, h j hj, neg_smul]

/-- the points of the negative simple roots are multiples of fundamental weights, up to one group element for each colour -/
theorem xv_base {ω : Q.B → Q.B →₀ ℝ} (hω : ∀ i j, fo Q (simpleRoot j) (ω i) = if j = i then 1 else 0) (b : Bool) :
    ∃ (t : Q.G) (s : ℝ), s ≠ 0 ∧ ∀ j, Q.chi.colour j = b → rp Q t (xv Q.chi (-simpleRoot j)) = s • ω j := by
  have pr : ∀ (b' : Bool) j, rp Q (Q.chi.prod b') (ω j) = if Q.chi.colour j = b' then ω j - (2 : ℝ) • simpleRoot j else ω j := by
    intro b' j
    unfold rp
    rw [F44.Bridge.prod_apply]
    have : ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = b'), (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (ω j)) • (simpleRoot i : Q.B →₀ ℝ) =
        if Q.chi.colour j = b' then (2 : ℝ) • simpleRoot j else 0 := by
      rw [Finset.sum_congr rfl fun i _ => show _ = if i = j then (2 : ℝ) • (simpleRoot i : Q.B →₀ ℝ) else 0 by
        have := hω j i; unfold fo at this; rw [this]; split_ifs <;> simp]
      rw [Finset.sum_ite_eq']; simp
    rw [this]; split_ifs <;> simp
  have cw : ∀ v, rp Q (cx Q) v = rp Q (Q.chi.prod true) (rp Q (Q.chi.prod false) v) := fun v => rp_mul _ _ v
  cases b with
  | true =>
    refine ⟨1, -(1 / 2), by norm_num, fun j hj => ?_⟩
    rw [rp_one, F44.Bridge.xv_eq_iff]
    change -(1 / 2 : ℝ) • ω j - rp Q (cx Q) (-(1 / 2 : ℝ) • ω j) = _
    rw [map_smul, cw, pr false, ite_eq_right (by rw [hj]; decide), pr true, ite_eq_left hj, smul_sub, smul_smul]; norm_num
  | false =>
    refine ⟨cx Q, 1 / 2, by norm_num, fun j hj => ?_⟩
    have h1 : xv Q.chi (-simpleRoot j) = (1 / 2 : ℝ) • rp Q (Q.chi.prod false) (ω j) := by
      rw [F44.Bridge.xv_eq_iff]
      change (1 / 2 : ℝ) • rp Q (Q.chi.prod false) (ω j) - rp Q (cx Q) ((1 / 2 : ℝ) • rp Q (Q.chi.prod false) (ω j)) = _
      have h2 : rp Q (Q.chi.prod false) (rp Q (Q.chi.prod false) (ω j)) = ω j := by rw [← rp_mul, F44.Bridge.prod_mul_self, rp_one]
      rw [map_smul, cw, h2, pr true, ite_eq_right (by rw [hj]; decide), pr false, ite_eq_left hj, smul_sub, smul_smul]; norm_num
    have h2 : rp Q (Q.chi.prod false) (rp Q (Q.chi.prod false) (ω j)) = ω j := by rw [← rp_mul, F44.Bridge.prod_mul_self, rp_one]
    rw [h1, map_smul, cw, h2, pr true, ite_eq_right (by rw [hj]; decide)]

/-- an element that fixes the sum of two fundamental weights fixes both -/
theorem fix_two {ω : Q.B → Q.B →₀ ℝ} (hω : ∀ i j, fo Q (simpleRoot j) (ω i) = if j = i then 1 else 0) {i i' : Q.B} {g : Q.G} (h : rp Q g (ω i + ω i') = ω i + ω i') : rp Q g (ω i) = ω i := by
  have hdom : ∀ k, 0 ≤ fo Q (simpleRoot k) (ω i + ω i') := by
    intro k; rw [map_add, hω, hω]; split_ifs <;> norm_num
  have h1 := (F8.fix_iff_mem_parabolic Q.cs hdom g).1 h
  have key : ∀ g' ∈ F8.parabolic Q.cs (F8.wallIndices Q.M (ω i + ω i')), rp Q g' (ω i) = ω i := by
    intro g' hg'
    refine Subgroup.closure_induction (p := fun g' _ => rp Q g' (ω i) = ω i) ?_ (rp_one _) ?_ ?_ hg'
    · rintro _ ⟨k, hk, rfl⟩
      have hk : fo Q (simpleRoot k) (ω i + ω i') = 0 := hk
      rw [map_add, hω, hω] at hk
      have hki : k ≠ i := by rintro rfl; simp only [ite_true] at hk; split_ifs at hk <;> norm_num at hk
      have := F16.Glue.geometricRepresentation_simple_apply Q.cs k (ω i)
      change rp Q (Q.cs.simple k) (ω i) = _ at this
      rw [this]
      have h3 := hω i k; unfold fo at h3; rw [h3, ite_eq_right hki]; simp
    · intro x y _ _ hx hy; rw [rp_mul, hy, hx]
    · intro x _ hx; rw [← hx, rp_inv]; exact hx.symm ▸ rfl
  exact key g h1

/-- a vector of a subspace that is fixed only by the elements that fix the subspace -/
theorem generic (S : Submodule ℝ (Q.B →₀ ℝ)) : ∃ z ∈ S, ∀ g : Q.G, rp Q g z = z → ∀ y ∈ S, rp Q g y = y := by
  classical
  let sub : Q.G → Submodule ℝ S := fun g => (LinearMap.ker (rp Q g - LinearMap.id)).comap S.subtype
  have msub : ∀ g (y : S), y ∈ sub g ↔ rp Q g y.1 = y.1 := by
    intro g y; simp only [sub, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, Submodule.subtype_apply, sub_eq_zero]
  let _ : Fintype Q.G := Fintype.ofFinite _
  let F : Finset (Submodule ℝ S) := (Finset.univ.image sub).filter fun p => p ≠ ⊤
  have hF : (⊤ : Submodule ℝ S) ∉ F := fun h => (Finset.mem_filter.1 h).2 rfl
  have h := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := S) (s := F) hF
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  refine ⟨z.1, z.2, fun g hg y hy => ?_⟩
  by_contra hne
  apply hz
  refine Set.mem_iUnion₂.2 ⟨sub g, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ g), fun ht => hne ?_⟩, (msub g z).2 hg⟩
  exact (msub g ⟨y, hy⟩).1 (ht ▸ Submodule.mem_top)
end One

namespace Fold

open Fold0

variable {Q Q' : CoxFactor} (Φ : Fold Q Q')

/-- **an element that fixes `x_a + x_(δ a)` fixes `x_a`** -/
theorem stab_sum {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {g : Q.G} (h : rp Q g (xv Q.chi a + xv Q.chi (Φ.D a)) = xv Q.chi a + xv Q.chi (Φ.D a)) : rp Q g (xv Q.chi a) = xv Q.chi a := by
  obtain ⟨m, i, rfl⟩ := lbl_ex Q ha
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  obtain ⟨w, ε, hε, h1⟩ := xv_lbl Q i m
  obtain ⟨t, s, hs, h2⟩ := xv_base Q hω (Q.chi.colour i)
  have hT : ∀ j, Q.chi.colour j = Q.chi.colour i → xv Q.chi (lbl Q m j) = (ε * s) • rp Q (w * t⁻¹) (ω j) := by
    intro j hj
    have h0 : xv Q.chi (-simpleRoot j) = s • rp Q t⁻¹ (ω j) := by rw [← map_smul, ← h2 j hj, rp_inv]
    rw [h1 j hj, h0, map_smul, smul_smul, rp_mul]
  have hne : ε * s ≠ 0 := mul_ne_zero hε hs
  rw [D_lbl, hT i rfl, hT (Φ.δ i) (Φ.col.2 i), ← smul_add, ← map_add, map_smul] at h
  have h3 := smul_right_injective _ hne h
  have h4 : rp Q ((w * t⁻¹)⁻¹ * (g * (w * t⁻¹))) (ω i + ω (Φ.δ i)) = ω i + ω (Φ.δ i) := by
    rw [rp_mul, rp_mul, h3, rp_inv]
  have h5 := fix_two Q hω h4
  rw [hT i rfl, map_smul]
  congr 1
  rw [← rp_mul]
  have h6 := congrArg (rp Q (w * t⁻¹)) h5
  rwa [← rp_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h6

/-- every fixed vector has a dominant translate by an element that commutes with the involution -/
theorem dom {z : Q.B →₀ ℝ} (hz : Φ.D z = z) : ∃ (u : Q.G) (w : Q'.G), Φ.Ab u w ∧ ∀ i, 0 ≤ fo Q (simpleRoot i) (rp Q u z) := by
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber Q'.cs (Φ.P z)
  obtain ⟨u, hu⟩ := Φ.ab_ex w
  refine ⟨u, w, hu, fun i => ?_⟩
  have h1 : Φ.D (rp Q u z) = rp Q u z := by rw [hu.1, hz]
  have h2 := Φ.form_fix h1 i
  rw [hu.2] at h2
  have h3 : 0 ≤ fo Q' (simpleRoot (Φ.π i)) (rp Q' w (Φ.P z)) := hw (Φ.π i)
  rw [h2] at h3
  have h4 := pos_of_mul_pos_of_pos_left' (Φ.fib_pos i) (Φ.scpos i) h3
  exact h4
where
  pos_of_mul_pos_of_pos_left' {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 0 ≤ x * (y * z)) : 0 ≤ z := by
    by_contra hz
    push Not at hz
    have := mul_neg_of_pos_of_neg hx (mul_neg_of_pos_of_neg hy hz)
    linarith

/-- If `v` moves the points `x_a`, `a` in a set `f` of labels, in a way that respects the involution, then a lift of an element of the folded group does the same. -/
theorem fusion (f : Set (Q.B →₀ ℝ)) (hf : ∀ a ∈ f, a ∈ aPos Q.cs) (v : Q.G) (hv : ∀ a ∈ f, Φ.D (rp Q v (xv Q.chi a)) = rp Q v (xv Q.chi (Φ.D a))) :
    ∃ (u : Q.G) (w : Q'.G), Φ.Ab u w ∧ ∀ a ∈ f, rp Q u (xv Q.chi a) = rp Q v (xv Q.chi a) := by
  let S : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) := fun a => xv Q.chi a + xv Q.chi (Φ.D a)
  have hDS : ∀ a, Φ.D (S a) = S a := fun a => by simp only [S]; rw [map_add, D_xv, D_xv, D_D, add_comm]
  let U := Submodule.span ℝ (S '' f)
  obtain ⟨z, hzU, hz⟩ := generic Q U
  have h1 : ∀ y ∈ U, Φ.D y = y := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => Φ.D y = y) ?_ (map_zero _) (fun x y _ _ hx hy => by rw [map_add, hx, hy]) (fun r x _ hx => by rw [map_smul, hx]) hy
    rintro _ ⟨a, _, rfl⟩; exact hDS a
  have h2 : ∀ y ∈ U, Φ.D (rp Q v y) = rp Q v y := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => Φ.D (rp Q v y) = rp Q v y) ?_ (by rw [map_zero, map_zero]) (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy]) (fun r x _ hx => by rw [map_smul, map_smul, hx]) hy
    rintro _ ⟨a, ha, rfl⟩
    have e1 := hv a ha
    have e2 : Φ.D (rp Q v (xv Q.chi (Φ.D a))) = rp Q v (xv Q.chi a) := by rw [← e1, D_D]
    simp only [S]; rw [map_add, map_add, e1, e2, add_comm]
  obtain ⟨u1, w1, a1, d1⟩ := Φ.dom (h1 z hzU)
  obtain ⟨u2, w2, a2, d2⟩ := Φ.dom (h2 z hzU)
  have e : rp Q (u2 * v * u1⁻¹) (rp Q u1 z) = rp Q u1 z := by
    refine F8.eq_of_mem_closedChamber Q.cs d1 ?_
    intro i
    have : rp Q (u2 * v * u1⁻¹) (rp Q u1 z) = rp Q u2 (rp Q v z) := by rw [rp_mul, rp_inv, rp_mul]
    change 0 ≤ fo Q (simpleRoot i) (rp Q (u2 * v * u1⁻¹) (rp Q u1 z))
    rw [this]; exact d2 i
  have e' : rp Q (u1⁻¹ * (u2 * v)) z = z := by
    rw [rp_mul, rp_mul u2 v]
    rw [rp_mul, rp_inv, rp_mul] at e
    rw [e, rp_inv]
  have h3 := hz _ e'
  refine ⟨u2⁻¹ * u1, w2⁻¹ * w1, Φ.ab_mul (Φ.ab_inv a2) a1, fun a ha => ?_⟩
  have h4 := Φ.stab_sum (hf a ha) (h3 (S a) (Submodule.subset_span ⟨a, ha, rfl⟩))
  rw [rp_mul, rp_mul u2 v] at h4
  have h5 := congrArg (rp Q u1) h4
  rw [rp_inv'] at h5
  rw [rp_mul, ← h5, rp_inv]

end Fold
end L85Row

/-! ### Folding: the vertices and the faces -/

namespace L85Row

open F16 F18 HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace Fold

open Fold0

variable {Q Q' : CoxFactor} (Φ : Fold Q Q')

theorem ab_cox : Φ.Ab (cx Q) (cx Q') := ⟨Φ.D_cox, Φ.P_cox⟩

/-- the vertex `p` of `CPF(Q)` lies above the vertex `v` of `CPF(Q')` -/
def Ov (p : CPFVtx Q.B) (v : CPFVtx Q'.B) : Prop :=
  Φ.La p.root v.root ∧ ∃ u w, Φ.Ab u w ∧ p.pt = rp Q u (xv Q.chi p.root) ∧ v.pt = rp Q' w (xv Q'.chi v.root)

variable {Φ}

theorem Ov.mem {p : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) : p ∈ verts (cpf Q.cs Q.chi) ∧ v ∈ verts (cpf Q'.cs Q'.chi) := by
  obtain ⟨h1, u, w, _, h2, h3⟩ := h
  exact ⟨(F44.Vert.mem_verts_cpf Q.cs Q.chi p).2 ⟨(Φ.la_mem h1).1, u, h2⟩, (F44.Vert.mem_verts_cpf Q'.cs Q'.chi v).2 ⟨(Φ.la_mem h1).2, w, h3⟩⟩

theorem Ov.dact {p : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) : Φ.Ov (dact Φ.δ p) v := by
  obtain ⟨h1, u, w, a, h2, h3⟩ := h
  refine ⟨Φ.la_D h1, u, w, a, ?_, h3⟩
  change Φ.D p.pt = rp Q u (xv Q.chi (Φ.D p.root))
  rw [h2, a.1, D_xv]

theorem Ov.act {p : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) {u : Q.G} {w : Q'.G} (a : Φ.Ab u w) : Φ.Ov (act Q.cs u p) (act Q'.cs w v) := by
  obtain ⟨h1, u', w', a', h2, h3⟩ := h
  refine ⟨h1, u * u', w * w', Φ.ab_mul a a', ?_, ?_⟩
  · change rp Q u p.pt = _; rw [h2, rp_mul]; rfl
  · change rp Q' w v.pt = _; rw [h3, rp_mul]; rfl

theorem Ov.rx {p : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) : Φ.Ov (Rx Q.chi p) (Rx Q'.chi v) := by
  have hm := h.mem
  obtain ⟨⟨m, i, h1, h1'⟩, u, w, a, h2, h3⟩ := h
  have r1 := F47.OptApi.rx_lift Q.cs Q.chi (levL Q) p hm.1
  have r2 := F47.OptApi.rx_lift Q'.cs Q'.chi (levL Q') v hm.2
  have l1 := lbl_lev Q m i
  have l2 := lbl_lev Q' m (Φ.π i)
  rw [Φ.l0_eq, Φ.ord] at l2
  have hlt := Nat.mod_lt (l0 Q i + 2 * m) (show 0 < Q.chi.order + 2 by omega)
  have s1 := lbl_step Q m i
  have s2 := lbl_step Q' m (Φ.π i)
  rw [Φ.l0_eq, Φ.ord] at s2
  have hR : Φ.La (Rphi Q.chi p.root) (Rphi Q'.chi v.root) := by rw [h1, h1']; exact Φ.la_R ⟨m, i, rfl, rfl⟩
  by_cases hc : (l0 Q i + 2 * m) % (Q.chi.order + 2) < Q.chi.order
  · -- a low level
    have nt : ∀ (Q : CoxFactor) (a : Q.B →₀ ℝ) (l : ℕ), a ∈ aPos Q.cs → a ∈ lev Q.chi l → l < Q.chi.order → a ∉ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
      intro Q a l ha hl hlt
      obtain ⟨k, _, hu⟩ := (levL Q).2.1 a ha
      have q1 := hu l ⟨by omega, hl⟩
      rintro (h | h)
      · have := hu _ ⟨by omega, h⟩; omega
      · have := hu _ ⟨by omega, h⟩; omega
    rw [ite_eq_left hc] at s1 s2
    have e1 := r1.2 (by rw [h1]; exact nt Q _ _ (lbl_mem Q m i) l1 hc)
    have e2 := r2.2 (by rw [h1']; exact nt Q' _ _ (lbl_mem Q' m _) l2 (by rw [Φ.ord]; exact hc))
    refine ⟨by rw [e1, e2]; exact hR, u * (cx Q)⁻¹, w * (cx Q')⁻¹, Φ.ab_mul a (Φ.ab_inv Φ.ab_cox), ?_, ?_⟩
    · rw [e1]; simp only
      rw [h1, ← lbl_succ, s1, xv_cox, rp_mul, rp_inv, h2, h1]
    · rw [e2]; simp only
      rw [h1', ← lbl_succ, s2, xv_cox, rp_mul, rp_inv, h3, h1']
  · rw [ite_eq_right hc] at s1 s2
    have tp : ∀ (Q : CoxFactor) (a : Q.B →₀ ℝ) (l : ℕ), a ∈ lev Q.chi l → Q.chi.order ≤ l → l < Q.chi.order + 2 → a ∈ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
      intro Q a l hl h1 h2
      rcases (show l = Q.chi.order ∨ l = Q.chi.order + 1 by omega) with e | e
      · left; rwa [e] at hl
      · right; rwa [e] at hl
    have e1 := r1.1 (by rw [h1]; exact tp Q _ _ l1 (by omega) hlt)
    have e2 := r2.1 (by rw [h1']; exact tp Q' _ _ l2 (by rw [Φ.ord]; omega) (by rw [Φ.ord]; exact hlt))
    refine ⟨by rw [e1, e2]; exact hR, u, w, a, ?_, ?_⟩
    · rw [e1]; simp only
      rw [h1, ← lbl_succ, s1, xv_neg, map_neg, h2, h1]
    · rw [e2]; simp only
      rw [h1', ← lbl_succ, s2, xv_neg, map_neg, h3, h1']

theorem Ov.rx_iter {p : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) (k : ℕ) : Φ.Ov ((Rx Q.chi)^[k] p) ((Rx Q'.chi)^[k] v) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.rx

theorem Ov.proj {p : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) : ∃ r : ℝ, 0 < r ∧ Φ.P p.root = r • v.root ∧ Φ.P p.pt = r • v.pt := by
  obtain ⟨h1, u, w, a, h2, h3⟩ := h
  obtain ⟨r, hr, h4⟩ := Φ.la_P h1
  exact ⟨r, hr, h4, by rw [h2, a.2, Φ.P_xv h4, map_smul, h3]⟩

theorem Ov.fun {p : CPFVtx Q.B} {v v' : CPFVtx Q'.B} (h : Φ.Ov p v) (h' : Φ.Ov p v') : v = v' := by
  obtain ⟨r, hr, h1, h2⟩ := h.proj
  obtain ⟨r', hr', h1', h2'⟩ := h'.proj
  obtain ⟨e1, e2⟩ := unit_uniq Q' (Φ.la_mem h.1).2 (Φ.la_mem h'.1).2 hr hr' (h1.symm.trans h1')
  subst e2
  have e3 := smul_right_injective _ hr.ne' (h2.symm.trans h2')
  cases v; cases v'; simp only at e1 e3; subst e1; subst e3; rfl

theorem dact_dact (p : CPFVtx Q.B) : F18.dact Φ.δ (F18.dact Φ.δ p) = p := by
  cases p
  change (⟨Φ.D (Φ.D _), Φ.D (Φ.D _)⟩ : CPFVtx Q.B) = _
  rw [D_D, D_D]

theorem Ov.inj {p p' : CPFVtx Q.B} {v : CPFVtx Q'.B} (h : Φ.Ov p v) (h' : Φ.Ov p' v) : p' = p ∨ p' = F18.dact Φ.δ p := by
  have key : ∀ {p p' : CPFVtx Q.B}, Φ.Ov p v → Φ.Ov p' v → p'.root = p.root → p' = p := by
    intro p p' h h' hr
    obtain ⟨r, hr0, h1, h2⟩ := h.proj
    obtain ⟨r', hr0', h1', h2'⟩ := h'.proj
    have e : r = r' := by
      rw [hr, h1] at h1'
      exact (unit_uniq Q' (Φ.la_mem h.1).2 (Φ.la_mem h.1).2 hr0 hr0' h1').2
    subst e
    obtain ⟨l1, u, w, a, q2, _⟩ := h
    obtain ⟨_, u', w', a', q2', _⟩ := h'
    rw [hr] at q2'
    have fx : ∀ {u : Q.G} {w : Q'.G}, Φ.Ab u w → Φ.D (rp Q u (xv Q.chi p.root + xv Q.chi (Φ.D p.root))) = rp Q u (xv Q.chi p.root + xv Q.chi (Φ.D p.root)) := by
      intro u w a; rw [a.1, map_add, D_xv, D_xv, D_D, add_comm]
    have pp : ∀ {u : Q.G} {w : Q'.G}, Φ.Ab u w → Φ.P (rp Q u (xv Q.chi p.root + xv Q.chi (Φ.D p.root))) = (2 : ℝ) • Φ.P (rp Q u (xv Q.chi p.root)) := by
      intro u w a; rw [map_add, map_add, ← D_xv, ← a.1, P_D, two_smul]
    have e2 : rp Q u' (xv Q.chi p.root + xv Q.chi (Φ.D p.root)) = rp Q u (xv Q.chi p.root + xv Q.chi (Φ.D p.root)) := by
      refine Φ.P_inj (fx a') (fx a) ?_
      rw [pp a', pp a, ← q2', ← q2, h2, h2']
    have e3 := Φ.stab_sum (Φ.la_mem l1).1 (g := u⁻¹ * u') (by rw [rp_mul, e2, rp_inv])
    rw [rp_mul] at e3
    have e4 := congrArg (rp Q u) e3
    rw [rp_inv'] at e4
    cases p; cases p'; simp only at hr q2 q2' e4; subst hr; rw [q2, q2', e4]
  rcases Φ.la_inj h.1 h'.1 with hr | hr
  · exact .inl (key h h' hr)
  · right
    rw [← key h h'.dact (by change Φ.D p'.root = _; rw [hr, D_D]), dact_dact]

theorem ov_ex {v : CPFVtx Q'.B} (hv : v ∈ verts (cpf Q'.cs Q'.chi)) : ∃ p, Φ.Ov p v := by
  obtain ⟨h1, w, h2⟩ := (F44.Vert.mem_verts_cpf Q'.cs Q'.chi v).1 hv
  obtain ⟨a, ha⟩ := Φ.la_down h1
  obtain ⟨u, hu⟩ := Φ.ab_ex w
  exact ⟨⟨a, rp Q u (xv Q.chi a)⟩, ha, u, w, hu, rfl, h2⟩

variable (Φ)

open Classical in

noncomputable def Lam (v : CPFVtx Q'.B) : Finset (CPFVtx Q.B) := if h : ∃ p, Φ.Ov p v then {h.choose, F18.dact Φ.δ h.choose} else ∅

variable {Φ}

theorem mem_Lam {p : CPFVtx Q.B} {v : CPFVtx Q'.B} : p ∈ Φ.Lam v ↔ Φ.Ov p v := by
  unfold Lam
  split_ifs with h
  · rw [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h1 => by rcases h1 with rfl | rfl; exacts [h.choose_spec, h.choose_spec.dact], fun h1 => h.choose_spec.inj h1⟩
  · exact iff_of_false (Finset.notMem_empty _) fun h1 => h ⟨p, h1⟩

theorem mem_U {s : Finset (CPFVtx Q'.B)} {p : CPFVtx Q.B} : p ∈ s.biUnion Φ.Lam ↔ ∃ v ∈ s, Φ.Ov p v := by
  rw [Finset.mem_biUnion]; simp only [mem_Lam]

/-- the union of fibres over a face is a face -/
theorem lam_face {s : Finset (CPFVtx Q'.B)} (hs : s ∈ cpf Q'.cs Q'.chi) : s.biUnion Φ.Lam ∈ cpf Q.cs Q.chi := by
  classical
  obtain ⟨f', hf', w, hw⟩ := (F16.CpfApi.mem_cpf_iff Q'.cs Q'.chi s).1 hs
  obtain ⟨g1, g2⟩ := (F16.CpfApi.mem_gammaC_iff Q'.chi f').1 hf'
  obtain ⟨u, hu⟩ := Φ.ab_ex w
  let f := (aPos Q.cs).filter fun a => ∃ b ∈ f', Φ.La a b
  have mf : ∀ a, a ∈ f ↔ ∃ b ∈ f', Φ.La a b := fun a => by
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨b, _, h⟩ := h; exact (Φ.la_mem h).1, h⟩⟩
  refine (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).2 ⟨f, (F16.CpfApi.mem_gammaC_iff Q.chi f).2 ⟨fun a ha => (Finset.mem_filter.1 ha).1, ?_⟩, u, fun p => ?_⟩
  · intro a ha a2 ha2 hne
    obtain ⟨b, hb, h1⟩ := (mf a).1 ha
    obtain ⟨b2, hb2, h2⟩ := (mf a2).1 ha2
    by_cases hbb : b = b2
    · subst hbb
      rcases Φ.la_inj h1 h2 with e | e
      · exact absurd e.symm hne
      · rw [e]; exact Φ.la_self (Φ.la_mem h1).1 (by rw [← e]; exact hne)
    · exact ((Φ.la_compat h1 h2).1 (g2 b hb b2 hb2 hbb)).1
  · rw [mem_U]
    constructor
    · rintro ⟨v, hv, h1⟩
      obtain ⟨b, hb, rfl⟩ := (hw v).1 hv
      refine ⟨p.root, (mf _).2 ⟨b, hb, h1.1⟩, ?_⟩
      have h2 : Φ.Ov ⟨p.root, rp Q u (xv Q.chi p.root)⟩ ⟨b, rp Q' w (xv Q'.chi b)⟩ := ⟨h1.1, u, w, hu, rfl, rfl⟩
      -- same root and same vertex below
      rcases h1.inj h2 with e | e
      · exact e
      · have e1 : p.root = Φ.D p.root := congrArg CPFVtx.root e
        have h3 := h1.dact.inj h2
        rcases h3 with h3 | h3
        · -- the root is fixed by the involution, so is the point
          have e2 : Φ.D p.pt = rp Q u (xv Q.chi p.root) := (congrArg CPFVtx.pt e).symm
          have e3 : rp Q u (xv Q.chi p.root) = p.pt := by
            have : Φ.D (rp Q u (xv Q.chi p.root)) = rp Q u (xv Q.chi p.root) := by rw [hu.1, D_xv, ← e1]
            rw [← this, ← e2, D_D]
          exact congrArg (CPFVtx.mk p.root) e3
        · rw [dact_dact] at h3; exact h3
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, h1⟩ := (mf a).1 ha
      exact ⟨_, (hw _).2 ⟨b, hb, rfl⟩, h1, u, w, hu, rfl, rfl⟩

/-- **each face that the involution keeps is a union of fibres over a face** -/
theorem lam_all {σ : Finset (CPFVtx Q.B)} (hσ : σ ∈ cpf Q.cs Q.chi) (hD : ∀ p ∈ σ, F18.dact Φ.δ p ∈ σ) : ∃ s ∈ cpf Q'.cs Q'.chi, σ = s.biUnion Φ.Lam := by
  classical
  obtain ⟨f, hf, v, hv⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi σ).1 hσ
  obtain ⟨g1, g2⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi f).1 hf
  have hfD : ∀ a ∈ f, Φ.D a ∈ f ∧ Φ.D (rp Q v (xv Q.chi a)) = rp Q v (xv Q.chi (Φ.D a)) := by
    intro a ha
    obtain ⟨a', ha', e⟩ := (hv _).1 (hD _ ((hv _).2 ⟨a, ha, rfl⟩))
    have e1 : a' = Φ.D a := congrArg CPFVtx.root e
    have e2 : rp Q v (xv Q.chi a') = Φ.D (rp Q v (xv Q.chi a)) := congrArg CPFVtx.pt e
    subst e1; exact ⟨ha', e2.symm⟩
  obtain ⟨u, w, hu, hfu⟩ := Φ.fusion (f : Set (Q.B →₀ ℝ)) (fun a ha => g1 (Finset.mem_coe.1 ha)) v (fun a ha => (hfD a (Finset.mem_coe.1 ha)).2)
  let f' := (aPos Q'.cs).filter fun b => ∃ a ∈ f, Φ.La a b
  have mf : ∀ b, b ∈ f' ↔ ∃ a ∈ f, Φ.La a b := fun b => by
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨b, _, h⟩ := h; exact (Φ.la_mem h).2, h⟩⟩
  let s : Finset (CPFVtx Q'.B) := f'.image fun b => ⟨b, rp Q' w (xv Q'.chi b)⟩
  have ms : ∀ x, x ∈ s ↔ ∃ b ∈ f', (⟨b, rp Q' w (xv Q'.chi b)⟩ : CPFVtx Q'.B) = x := fun x => Finset.mem_image
  refine ⟨s, (F16.CpfApi.mem_cpf_iff Q'.cs Q'.chi s).2 ⟨f', (F16.CpfApi.mem_gammaC_iff Q'.chi f').2 ⟨fun b hb => (Finset.mem_filter.1 hb).1, ?_⟩, w, ms⟩, ?_⟩
  · intro b hb b2 hb2 hne
    obtain ⟨a, ha, h1⟩ := (mf b).1 hb
    obtain ⟨a2, ha2, h2⟩ := (mf b2).1 hb2
    refine (Φ.la_compat h1 h2).2 ⟨g2 a ha a2 ha2 ?_, g2 a ha _ (hfD a2 ha2).1 ?_⟩
    · rintro rfl; exact hne (Φ.la_fun h1 h2)
    · rintro rfl; exact hne (Φ.la_fun h1 (Φ.la_D h2))
  · ext p
    rw [mem_U]
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := (hv p).1 hp
      obtain ⟨b, hb⟩ := Φ.la_up (g1 ha)
      exact ⟨_, (ms _).2 ⟨b, (mf b).2 ⟨a, ha, hb⟩, rfl⟩, hb, u, w, hu, (hfu a (Finset.mem_coe.2 ha)).symm, rfl⟩
    · rintro ⟨x, hx, h1⟩
      obtain ⟨b, hb, rfl⟩ := (ms x).1 hx
      obtain ⟨a, ha, h2⟩ := (mf b).1 hb
      have hp0 : (⟨a, rp Q v (xv Q.chi a)⟩ : CPFVtx Q.B) ∈ σ := (hv _).2 ⟨a, ha, rfl⟩
      have h3 : Φ.Ov ⟨a, rp Q v (xv Q.chi a)⟩ ⟨b, rp Q' w (xv Q'.chi b)⟩ := ⟨h2, u, w, hu, (hfu a (Finset.mem_coe.2 ha)).symm, rfl⟩
      rcases h3.inj h1 with e | e
      · rw [e]; exact hp0
      · rw [e]; exact hD _ hp0

/-- unions of fibres determine the set below -/
theorem lam_inj {s s' : Finset (CPFVtx Q'.B)} (hs : ∀ v ∈ s, v ∈ verts (cpf Q'.cs Q'.chi)) (hs' : ∀ v ∈ s', v ∈ verts (cpf Q'.cs Q'.chi)) (h : s.biUnion Φ.Lam = s'.biUnion Φ.Lam) : s = s' := by
  have key : ∀ {s s' : Finset (CPFVtx Q'.B)}, (∀ v ∈ s, v ∈ verts (cpf Q'.cs Q'.chi)) → s.biUnion Φ.Lam = s'.biUnion Φ.Lam → s ⊆ s' := by
    intro s s' hs h v hv
    obtain ⟨p, hp⟩ := ov_ex (Φ := Φ) (hs v hv)
    obtain ⟨v', hv', hp'⟩ := mem_U.1 (h ▸ mem_U.2 ⟨v, hv, hp⟩)
    rw [hp.fun hp']; exact hv'
  exact Finset.Subset.antisymm (key hs h) (key hs' h.symm)

/-- maps that agree on both levels -/
theorem lam_image {T : CPFVtx Q.B → CPFVtx Q.B} {T' : CPFVtx Q'.B → CPFVtx Q'.B} (hT : ∀ p v, Φ.Ov p v → Φ.Ov (T p) (T' v)) (hc : ∀ p ∈ verts (cpf Q.cs Q.chi), F18.dact Φ.δ (T p) = T (F18.dact Φ.δ p))
    {s : Finset (CPFVtx Q'.B)} (hs : ∀ v ∈ s, v ∈ verts (cpf Q'.cs Q'.chi)) : (s.biUnion Φ.Lam).image T = (s.image T').biUnion Φ.Lam := by
  ext q
  rw [mem_U, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv, h1⟩ := mem_U.1 hp
    exact ⟨T' v, Finset.mem_image_of_mem _ hv, hT p v h1⟩
  · rintro ⟨v', hv', h1⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨p, hp⟩ := ov_ex (Φ := Φ) (hs v hv)
    rcases (hT p v hp).inj h1 with rfl | rfl
    · exact ⟨p, mem_U.2 ⟨v, hv, hp⟩, rfl⟩
    · exact ⟨F18.dact Φ.δ p, mem_U.2 ⟨v, hv, hp.dact⟩, (hc p hp.mem.1).symm⟩

theorem lam_dact (s : Finset (CPFVtx Q'.B)) : (s.biUnion Φ.Lam).image (F18.dact Φ.δ) = s.biUnion Φ.Lam := by
  ext q
  rw [Finset.mem_image, mem_U]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv, h1⟩ := mem_U.1 hp
    exact ⟨v, hv, h1.dact⟩
  · rintro ⟨v, hv, h1⟩
    exact ⟨F18.dact Φ.δ q, mem_U.2 ⟨v, hv, h1.dact⟩, dact_dact q⟩

/-- a description of the faces of `CPF(Q)` that `R^j ∘ u` and the involution keep (`u` a lift of `w`) gives one of the faces of `CPF(Q')` that `R^j ∘ w` keeps. -/
theorem pack_fold {t e : ℕ} {a : Fin (t + 1) → ℕ} {j : ℕ} {u : Q.G} {w : Q'.G} (hu : Φ.Ab u w) {Ψ : L85Punct.Arc (Fin (t + 1) × ZMod e) → Finset (CPFVtx Q.B)}
    (H : Pack a (cpf Q.cs Q.chi) (fun s => s.image (fun v => (Rx Q.chi)^[j] (act Q.cs u v)) = s ∧ s.image (F18.dact Φ.δ) = s) Ψ) :
    ∃ Ψ' : L85Punct.Arc (Fin (t + 1) × ZMod e) → Finset (CPFVtx Q'.B), Pack a (cpf Q'.cs Q'.chi) (fun s => s.image (fun v => (Rx Q'.chi)^[j] (act Q'.cs w v)) = s) Ψ' := by
  have hv : ∀ {s : Finset (CPFVtx Q'.B)}, s ∈ cpf Q'.cs Q'.chi → ∀ v ∈ s, v ∈ verts (cpf Q'.cs Q'.chi) := fun hs v hv => F44.Vert.mem_verts_of_mem_face Q'.cs Q'.chi hs hv
  have hT : ∀ p v, Φ.Ov p v → Φ.Ov ((Rx Q.chi)^[j] (act Q.cs u p)) ((Rx Q'.chi)^[j] (act Q'.cs w v)) := fun p v h => (h.act hu).rx_iter j
  have hc : ∀ p ∈ verts (cpf Q.cs Q.chi), F18.dact Φ.δ ((Rx Q.chi)^[j] (act Q.cs u p)) = (Rx Q.chi)^[j] (act Q.cs u (F18.dact Φ.δ p)) := by
    intro p hp
    rw [F52.Shared.dact_rx_iter Q Φ.col j (F52.Shared.act_mem_verts Q u hp)]
    congr 1
    change (⟨Φ.D p.root, Φ.D (rp Q u p.pt)⟩ : CPFVtx Q.B) = ⟨Φ.D p.root, rp Q u (Φ.D p.pt)⟩
    rw [hu.1]
  refine H.transfer Φ.Lam ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs v h
    obtain ⟨p, hp⟩ := ov_ex (Φ := Φ) (hv hs v h)
    exact ⟨p, mem_Lam.2 hp⟩
  · intro s _ v _ s' _ v' _ p hp hp'
    exact (mem_Lam.1 hp).fun (mem_Lam.1 hp')
  · exact fun s hs s' h => (F16.CpfApi.cpf_isComplex Q'.cs Q'.chi).2 s hs s' h
  · exact fun s hs => lam_face hs
  · intro s hs
    have e := lam_image (Φ := Φ) hT hc (hv hs)
    constructor
    · intro h; exact ⟨by rw [e, h], lam_dact s⟩
    · rintro ⟨h, _⟩
      rw [e] at h
      refine lam_inj (Φ := Φ) (fun v h1 => ?_) (hv hs) h
      obtain ⟨v, h2, rfl⟩ := Finset.mem_image.1 h1
      exact (rot_bij Q' j w).1 v (hv hs v h2)
  · rintro σ hσ ⟨_, h⟩
    exact lam_all hσ fun p hp => h ▸ Finset.mem_image_of_mem _ hp

end Fold
end L85Row

/-! ### Folding: the half turn -/

namespace L85Row

open F16 F18 HXL85CYC
open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem orbit_transfer {U U' : Type} [LinearOrder U] [LinearOrder U'] {Y : Finset (Finset U)} {T : U → U} {Y' : Finset (Finset U')} {T' : U' → U'} (Λ : U' → Finset U)
    (hne : ∀ s ∈ Y', ∀ v ∈ s, (Λ v).Nonempty) (hdis : ∀ s ∈ Y', ∀ v ∈ s, ∀ s' ∈ Y', ∀ v' ∈ s', ∀ p ∈ Λ v, p ∈ Λ v' → v = v')
    (hdown : ∀ s ∈ Y', ∀ s' ⊆ s, s' ∈ Y') (hface : ∀ s ∈ Y', s.biUnion Λ ∈ Y) (hinv : ∀ s ∈ Y', s.image T' = s ↔ (s.biUnion Λ).image T = s.biUnion Λ)
    (hdownY : ∀ s ∈ Y, ∀ s' ⊆ s, s' ∈ Y) (hall : ∀ σ ∈ Y, σ.image T = σ → ∃ s ∈ Y', σ = s.biUnion Λ) (h : SHL.Shellable (orbitC Y' T')) : SHL.Shellable (orbitC Y T) := by
  classical
  have hsub : ∀ s ∈ Y', ∀ s' ∈ Y', s.biUnion Λ ⊆ s'.biUnion Λ → s ⊆ s' := by
    intro s hs s' hs' h v hv
    obtain ⟨p, hp⟩ := hne s hs v hv
    obtain ⟨v', hv', hp'⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨v, hv, hp⟩))
    rw [hdis s hs v hv s' hs' v' hv' p hp hp']; exact hv'
  have hinj : ∀ s ∈ Y', ∀ s' ∈ Y', s.biUnion Λ = s'.biUnion Λ → s = s' := fun s hs s' hs' h => Finset.Subset.antisymm (hsub s hs s' hs' h.le) (hsub s' hs' s hs h.ge)
  let Θ : AtomOf U' → AtomOf U := fun A => ⟨A.val.biUnion Λ⟩
  have hat : ∀ s, s ∈ atoms Y T ↔ ∃ s' ∈ atoms Y' T', s'.biUnion Λ = s := by
    intro s
    rw [F16.OrbitApi.mem_atoms_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨s', hs', rfl⟩ := hall s h1 h3
      refine ⟨s', F16.OrbitApi.mem_atoms_iff.2 ⟨hs', ?_, (hinv s' hs').2 h3, fun t ht hts htn hti => ?_⟩, rfl⟩
      · obtain ⟨p, hp⟩ := h2; obtain ⟨v, hv, _⟩ := Finset.mem_biUnion.1 hp; exact ⟨v, hv⟩
      · obtain ⟨v, hv⟩ := htn
        obtain ⟨p, hp⟩ := hne t ht v hv
        exact hinj t ht s' hs' (h4 _ (hface t ht) (Finset.biUnion_subset_biUnion_of_subset_left _ hts) ⟨p, Finset.mem_biUnion.2 ⟨v, hv, hp⟩⟩ ((hinv t ht).1 hti))
    · rintro ⟨s', hs', rfl⟩
      obtain ⟨h1, ⟨v, hv⟩, h3, h4⟩ := F16.OrbitApi.mem_atoms_iff.1 hs'
      obtain ⟨p, hp⟩ := hne s' h1 v hv
      refine ⟨hface s' h1, ⟨p, Finset.mem_biUnion.2 ⟨v, hv, hp⟩⟩, (hinv s' h1).1 h3, fun t ht hts htn hti => ?_⟩
      obtain ⟨t', ht', rfl⟩ := hall t ht hti
      obtain ⟨q, hq⟩ := htn
      obtain ⟨v', hv', _⟩ := Finset.mem_biUnion.1 hq
      rw [h4 t' ht' (hsub t' ht' s' h1 hts) ⟨v', hv'⟩ ((hinv t' ht').2 hti)]
  have hun : ∀ A : Finset (AtomOf U'), (A.image Θ).biUnion AtomOf.val = (A.biUnion AtomOf.val).biUnion Λ := fun A => by
    rw [Finset.image_biUnion, Finset.biUnion_biUnion]
  have hvY : ∀ a ∈ (atoms Y' T').map (AtomOf.emb U'), a.val ∈ Y' := fun a ha => (F16.OrbitApi.mem_atoms_iff.1 (HXL85CYC.mem_atomsA.1 ha)).1
  have him : orbitC Y T = (orbitC Y' T').image (Finset.image Θ) := by
    ext A
    rw [F16.OrbitApi.mem_orbitC_iff, Finset.mem_image]
    constructor
    · rintro ⟨hA, hU⟩
      have hsubA : A ⊆ ((atoms Y' T').map (AtomOf.emb U')).image Θ := by
        intro B hB
        obtain ⟨s', hs', h1⟩ := (hat _).1 (HXL85CYC.mem_atomsA.1 (hA hB))
        refine Finset.mem_image.2 ⟨⟨s'⟩, HXL85CYC.mem_atomsA.2 hs', ?_⟩
        cases B; exact congrArg AtomOf.mk h1
      obtain ⟨A', hA', rfl⟩ := Finset.subset_image_iff.1 hsubA
      rw [hun] at hU
      refine ⟨A', F16.OrbitApi.mem_orbitC_iff.2 ⟨hA', ?_⟩, rfl⟩
      have hTU : ((A'.biUnion AtomOf.val).biUnion Λ).image T = (A'.biUnion AtomOf.val).biUnion Λ := by
        rw [Finset.biUnion_biUnion, Finset.biUnion_image]
        refine Finset.biUnion_congr rfl fun a ha => ?_
        have h2 := F16.OrbitApi.mem_atoms_iff.1 (HXL85CYC.mem_atomsA.1 (hA' ha))
        exact (hinv _ h2.1).1 h2.2.2.1
      obtain ⟨s', hs', h3⟩ := hall _ hU hTU
      refine hdown s' hs' _ fun v hv => ?_
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨p, hp⟩ := hne _ (hvY a (hA' ha)) v hva
      obtain ⟨v', hv', hp'⟩ := Finset.mem_biUnion.1 (h3 ▸ Finset.mem_biUnion.2 ⟨v, hv, hp⟩ : p ∈ s'.biUnion Λ)
      rw [hdis _ (hvY a (hA' ha)) v hva s' hs' v' hv' p hp hp']; exact hv'
    · rintro ⟨A', hA', rfl⟩
      obtain ⟨h1, h2⟩ := F16.OrbitApi.mem_orbitC_iff.1 hA'
      refine ⟨fun B hB => ?_, by rw [hun]; exact hface _ h2⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hB
      exact HXL85CYC.mem_atomsA.2 ((hat _).2 ⟨a.val, HXL85CYC.mem_atomsA.1 (h1 ha), rfl⟩)
  rw [him]
  refine (HXREDJAux.shellable_image Θ _ (by
    intro a ha a' ha' h
    obtain ⟨s, hs, h3⟩ : ∃ s ∈ orbitC Y' T', a ∈ s := by simpa using ha
    obtain ⟨s', hs', h3'⟩ : ∃ s ∈ orbitC Y' T', a' ∈ s := by simpa using ha'
    have q := hvY a ((F16.OrbitApi.mem_orbitC_iff.1 hs).1 h3)
    have q' := hvY a' ((F16.OrbitApi.mem_orbitC_iff.1 hs').1 h3')
    have := hinj _ q _ q' (AtomOf.mk.inj h)
    cases a; cases a'; exact congrArg AtomOf.mk this) h).1

/-- a product of simple reflections fixes exactly the vectors that each of them fixes -/
theorem fix_prod (Q : CoxFactor) (l : List Q.B) (hl : l.Nodup) : ∀ v : Q.B →₀ ℝ, rp Q (l.map Q.cs.simple).prod v = v ↔ ∀ i ∈ l, fo Q (simpleRoot i) v = 0 := by
  have rs : ∀ (i : Q.B) v, rp Q (Q.cs.simple i) v = v - (2 * fo Q (simpleRoot i) v) • simpleRoot i := fun i v => F16.Glue.geometricRepresentation_simple_apply Q.cs i v
  -- the product changes only the coefficients in the list
  have coef : ∀ (l : List Q.B) (v : Q.B →₀ ℝ) (k : Q.B), k ∉ l → rp Q (l.map Q.cs.simple).prod v k = v k := by
    intro l
    induction l with
    | nil => intro v k _; simp only [List.map_nil, List.prod_nil]; rw [rp_one]
    | cons i l ih =>
      intro v k hk
      rw [List.mem_cons, not_or] at hk
      rw [List.map_cons, List.prod_cons, rp_mul, rs, Finsupp.sub_apply, ih v k hk.2]
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hk.1]
  induction l with
  | nil => intro v; simp only [List.map_nil, List.prod_nil]; rw [rp_one]; simp
  | cons i l ih =>
    intro v
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, rp_mul]
    constructor
    · intro h
      have h0 : fo Q (simpleRoot i) (rp Q (l.map Q.cs.simple).prod v) = 0 := by
        have h1 := DFunLike.congr_fun h i
        rw [rs, Finsupp.sub_apply, coef l v i hi] at h1
        simp [simpleRoot] at h1
        exact h1
      rw [rs, h0] at h
      simp only [mul_zero, zero_smul, sub_zero] at h
      rw [h] at h0
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact h0
      · exact (ih hl' v).1 h j hj
    · intro h
      rw [(ih hl' v).2 fun j hj => h j (List.mem_cons_of_mem _ hj), rs, h i (List.mem_cons_self ..)]; simp

namespace Fold

open Fold0

variable {Q Q' : CoxFactor} (Φ : Fold Q Q')

theorem dact_vert {p : CPFVtx Q.B} (hp : p ∈ verts (cpf Q.cs Q.chi)) : F18.dact Φ.δ p ∈ verts (cpf Q.cs Q.chi) := F52.Shared.dact_mem_verts Q Φ.col hp

/-- if a dominant vector `z` is fixed by `D ∘ g` and only the elements that fix the whole fixed space of `D ∘ g` fix `z`, then the orbit complex of
`p ↦ D (g p)` is an identity row of the folded system. -/
theorem twist_normal (g : Q.G) (z : Q.B →₀ ℝ) (hz : Φ.D (rp Q g z) = z) (hzg : ∀ h : Q.G, rp Q h z = z → ∀ y, Φ.D (rp Q g y) = y → rp Q h y = y)
    (hdom : ∀ i, 0 ≤ fo Q (simpleRoot i) z) : SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun p => F18.dact Φ.δ (act Q.cs g p)) := by
  classical
  have e1 : rp Q g z = Φ.D z := by rw [← hz, D_D, hz]
  have e2 : rp Q g z = z := by
    refine F8.eq_of_mem_closedChamber Q.cs hdom fun i => ?_
    change 0 ≤ fo Q (simpleRoot i) (rp Q g z)
    rw [e1]
    have := Φ.form_D (Φ.δ i) z
    rw [Φ.inv] at this; rw [this]; exact hdom _
  have e3 : Φ.D z = z := by rw [← e1, e2]
  have fg : ∀ y, Φ.D (rp Q g y) = y → rp Q g y = y ∧ Φ.D y = y := by
    intro y hy
    have h1 := hzg g e2 y hy
    exact ⟨h1, by rw [h1] at hy; exact hy⟩
  let I : Finset Q.B := Finset.univ.filter fun i => fo Q (simpleRoot i) z = 0
  have mI : ∀ i, i ∈ I ↔ fo Q (simpleRoot i) z = 0 := fun i => by simp [I]
  have rs : ∀ (i : Q.B) v, rp Q (Q.cs.simple i) v = v - (2 * fo Q (simpleRoot i) v) • simpleRoot i := fun i v => F16.Glue.geometricRepresentation_simple_apply Q.cs i v
  -- the fixed space
  have mF : ∀ y, Φ.D (rp Q g y) = y ↔ Φ.D y = y ∧ ∀ i ∈ I, fo Q (simpleRoot i) y = 0 := by
    intro y
    constructor
    · intro hy
      refine ⟨(fg y hy).2, fun i hi => ?_⟩
      have h1 := hzg (Q.cs.simple i) (by rw [rs, (mI i).1 hi]; simp) y hy
      rw [rs] at h1
      have h2 := DFunLike.congr_fun h1 i
      simp [simpleRoot] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      have h3 := (F8.fix_iff_mem_parabolic Q.cs hdom g).1 e2
      have h4 : rp Q g y = y := by
        refine Subgroup.closure_induction (p := fun g' _ => rp Q g' y = y) ?_ (rp_one _) ?_ ?_ h3
        · rintro _ ⟨i, hi, rfl⟩
          rw [rs, h2 i ((mI i).2 hi)]; simp
        · intro x y' _ _ hx hy; rw [rp_mul, hy, hx]
        · intro x _ hx
          have := congrArg (rp Q x⁻¹) hx
          rw [rp_inv] at this; exact this.symm
      rw [h4, h1]
  let L := (I.image Φ.π).toList
  let w' : Q'.G := (L.map Q'.cs.simple).prod
  have mw : ∀ v, rp Q' w' v = v ↔ ∀ i ∈ I, fo Q' (simpleRoot (Φ.π i)) v = 0 := by
    intro v
    rw [fix_prod Q' L (Finset.nodup_toList _)]
    simp only [L, Finset.mem_toList, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  -- a vertex over a fixed point
  have mP : ∀ y, Φ.D y = y → ((∀ i ∈ I, fo Q (simpleRoot i) y = 0) ↔ rp Q' w' (Φ.P y) = Φ.P y) := by
    intro y hy
    rw [mw]
    refine forall₂_congr fun i _ => ?_
    rw [Φ.form_fix hy i]
    have h1 := (Φ.fib_pos i).ne'; have h2 := (Φ.scpos i).ne'
    simp [h1, h2]
  let T : CPFVtx Q.B → CPFVtx Q.B := fun p => F18.dact Φ.δ (act Q.cs g p)
  let T' : CPFVtx Q'.B → CPFVtx Q'.B := act Q'.cs w'
  have hv : ∀ {s : Finset (CPFVtx Q'.B)}, s ∈ cpf Q'.cs Q'.chi → ∀ v ∈ s, v ∈ verts (cpf Q'.cs Q'.chi) := fun hs v hv => F44.Vert.mem_verts_of_mem_face Q'.cs Q'.chi hs hv
  have hvQ : ∀ {s : Finset (CPFVtx Q.B)}, s ∈ cpf Q.cs Q.chi → ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun hs v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv
  -- the sum of the two points of a fibre
  have sm : ∀ p v, Φ.Ov p v → ∃ r : ℝ, 0 < r ∧ Φ.D (p.pt + Φ.D p.pt) = p.pt + Φ.D p.pt ∧ Φ.P (p.pt + Φ.D p.pt) = (2 * r) • v.pt ∧
      (rp Q g (p.pt + Φ.D p.pt) = p.pt + Φ.D p.pt → rp Q g p.pt = p.pt) := by
    intro p v h
    obtain ⟨r, hr, _, h2⟩ := h.proj
    refine ⟨r, hr, by rw [map_add, D_D, add_comm], by rw [map_add, P_D, h2, ← two_smul ℝ, smul_smul], fun h3 => ?_⟩
    obtain ⟨l1, u, w, a, q2, _⟩ := h
    rw [q2, a.1, D_xv, ← map_add] at h3
    have h4 := Φ.stab_sum (Φ.la_mem l1).1 (g := u⁻¹ * (g * u)) (by rw [rp_mul, rp_mul, h3, rp_inv])
    rw [rp_mul, rp_mul] at h4
    have h5 := congrArg (rp Q u) h4
    rw [rp_inv'] at h5
    rw [q2]; exact h5
  have fixT' : ∀ s ∈ cpf Q'.cs Q'.chi, s.image T' = s ↔ ∀ v ∈ s, rp Q' w' v.pt = v.pt := by
    intro s hs
    constructor
    · intro h v hv'
      have h1 : T' v ∈ s := h ▸ Finset.mem_image_of_mem _ hv'
      exact congrArg CPFVtx.pt (F16.CpfApi.cpf_root_injOn Q'.cs Q'.chi s hs _ h1 v hv' rfl)
    · intro h
      have : s.image T' = s.image id := Finset.image_congr fun v hv' => by
        change (⟨v.root, rp Q' w' v.pt⟩ : CPFVtx Q'.B) = v
        rw [h v (Finset.mem_coe.1 hv')]
      rw [this, Finset.image_id]
  -- on a fibre over a fixed point the map is the involution
  have fibT : ∀ p v, Φ.Ov p v → rp Q' w' v.pt = v.pt → T p = F18.dact Φ.δ p := by
    intro p v h h1
    obtain ⟨r, hr, s1, s2, s3⟩ := sm p v h
    have h2 : Φ.D (rp Q g (p.pt + Φ.D p.pt)) = p.pt + Φ.D p.pt := by
      refine (mF _).2 ⟨s1, (mP _ s1).2 ?_⟩
      rw [s2, map_smul, h1]
    have h3 := s3 (fg _ h2).1
    change F18.dact Φ.δ (⟨p.root, rp Q g p.pt⟩ : CPFVtx Q.B) = _
    rw [h3]
  -- an invariant face: the map is the involution on it, and the points below are fixed
  have invT : ∀ σ ∈ cpf Q.cs Q.chi, σ.image T = σ → (∀ p ∈ σ, T p = F18.dact Φ.δ p) := by
    intro σ hσ h p hp
    have h1 : T p ∈ σ := h ▸ Finset.mem_image_of_mem _ hp
    have h2 : T (T p) ∈ σ := h ▸ Finset.mem_image_of_mem _ h1
    have h3 : T (T p) = p := F16.CpfApi.cpf_root_injOn Q.cs Q.chi σ hσ _ h2 p hp (Φ.D_D p.root)
    have h4 : Φ.D (rp Q g (Φ.D (rp Q g p.pt))) = p.pt := congrArg CPFVtx.pt h3
    obtain ⟨f, hf, v, hv'⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi σ).1 hσ
    obtain ⟨a, ha, h5⟩ := (hv' p).1 hp
    obtain ⟨a', ha', h6⟩ := (hv' _).1 h1
    have e5 : p.root = a := (congrArg CPFVtx.root h5).symm
    have e6 : a' = Φ.D p.root := congrArg CPFVtx.root h6
    have e7 : p.pt = rp Q v (xv Q.chi p.root) := by rw [e5]; exact (congrArg CPFVtx.pt h5).symm
    have e8 : Φ.D (rp Q g p.pt) = rp Q v (xv Q.chi (Φ.D p.root)) := by rw [← e6]; exact (congrArg CPFVtx.pt h6).symm
    have h7 : Φ.D (rp Q g (p.pt + Φ.D (rp Q g p.pt))) = p.pt + Φ.D (rp Q g p.pt) := by rw [map_add, map_add, h4, add_comm]
    have h8 := (fg _ h7).1
    rw [e8, e7, ← map_add] at h8
    have ha0 : p.root ∈ aPos Q.cs := ((F44.Vert.mem_verts_cpf Q.cs Q.chi p).1 (hvQ hσ p hp)).1
    have h9 := Φ.stab_sum ha0 (g := v⁻¹ * (g * v)) (by rw [rp_mul, rp_mul, h8, rp_inv])
    rw [rp_mul, rp_mul] at h9
    have h10 := congrArg (rp Q v) h9
    rw [rp_inv', ← e7] at h10
    change F18.dact Φ.δ (⟨p.root, rp Q g p.pt⟩ : CPFVtx Q.B) = _
    rw [h10]
  have ptT : ∀ s ∈ cpf Q'.cs Q'.chi, (s.biUnion Φ.Lam).image T = s.biUnion Φ.Lam → ∀ v ∈ s, rp Q' w' v.pt = v.pt := by
    intro s hs h v hv'
    obtain ⟨p, hp⟩ := ov_ex (Φ := Φ) (hv hs v hv')
    have hpU : p ∈ s.biUnion Φ.Lam := mem_U.2 ⟨v, hv', hp⟩
    have h1 := invT _ (lam_face hs) h p hpU
    have h2 : Φ.D (rp Q g p.pt) = Φ.D p.pt := congrArg CPFVtx.pt h1
    have h3 : rp Q g p.pt = p.pt := by rw [← Φ.D_D (rp Q g p.pt), h2, D_D]
    have h4 := invT _ (lam_face hs) h _ (mem_U.2 ⟨v, hv', hp.dact⟩ : F18.dact Φ.δ p ∈ s.biUnion Φ.Lam)
    have h5 : Φ.D (rp Q g (Φ.D p.pt)) = Φ.D (Φ.D p.pt) := congrArg CPFVtx.pt h4
    obtain ⟨r, hr, s1, s2, _⟩ := sm p v hp
    have h6 : Φ.D (rp Q g (p.pt + Φ.D p.pt)) = p.pt + Φ.D p.pt := by rw [map_add, map_add, h2, h5, D_D, add_comm]
    have h7 := (mP _ s1).1 ((mF _).1 h6).2
    rw [s2, map_smul] at h7
    exact smul_right_injective _ (show 2 * r ≠ 0 by positivity) h7
  have base : SHL.Shellable (orbitC (cpf Q'.cs Q'.chi) T') := (row_iff (g := AP w') fun v hv => rfl).1 (row_id w')
  refine orbit_transfer (T' := T') Φ.Lam ?_ ?_ ?_ (fun s hs => lam_face hs) ?_ ?_ ?_ base
  · intro s hs v h
    obtain ⟨p, hp⟩ := ov_ex (Φ := Φ) (hv hs v h)
    exact ⟨p, mem_Lam.2 hp⟩
  · intro s _ v _ s' _ v' _ p hp hp'
    exact (mem_Lam.1 hp).fun (mem_Lam.1 hp')
  · exact fun s hs s' h => (F16.CpfApi.cpf_isComplex Q'.cs Q'.chi).2 s hs s' h
  · intro s hs
    rw [fixT' s hs]
    constructor
    · intro h
      have : (s.biUnion Φ.Lam).image T = (s.biUnion Φ.Lam).image (F18.dact Φ.δ) := Finset.image_congr fun p hp => by
        obtain ⟨v, hv', h1⟩ := mem_U.1 (Finset.mem_coe.1 hp)
        exact fibT p v h1 (h v hv')
      exact this.trans (lam_dact s)
    · exact ptT s hs
  · exact fun s hs s' h => (F16.CpfApi.cpf_isComplex Q.cs Q.chi).2 s hs s' h
  · intro σ hσ h
    refine lam_all hσ fun p hp => ?_
    rw [← invT σ hσ h p hp]; exact h ▸ Finset.mem_image_of_mem T hp

end Fold
end L85Row

/-! ### Folding: all twisted rows, and the half turn -/

namespace L85Row

open F16 F18 HXL85CYC
open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace Fold

open Fold0

variable {Q Q' : CoxFactor} (Φ : Fold Q Q')

theorem DD : Φ.δ * Φ.δ = 1 := Equiv.ext Φ.inv

/-- the involution on the group -/
theorem phi_rp (k : Q.G) (y : Q.B →₀ ℝ) : rp Q (F52.Shared.phiD Q Φ.δ Φ.col.1 k) y = Φ.D (rp Q k (Φ.D y)) := by
  have h := congrArg CPFVtx.pt (F52.Shared.dact_act Q Φ.col k (⟨0, Φ.D y⟩ : CPFVtx Q.B))
  change Φ.D (rp Q k (Φ.D y)) = rp Q _ (Φ.D (Φ.D y)) at h
  rw [D_D] at h; exact h.symm

/-- for every group element `g` the orbit complex of `p ↦ D (g p)` is pure and shellable. -/
theorem twist_row (g : Q.G) : SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun p => F18.dact Φ.δ (act Q.cs g p)) := by
  classical
  let F0 : Submodule ℝ (Q.B →₀ ℝ) := LinearMap.ker (Φ.D ∘ₗ rp Q g - LinearMap.id)
  have mF : ∀ y, y ∈ F0 ↔ Φ.D (rp Q g y) = y := fun y => by
    simp only [F0, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, sub_eq_zero]
  obtain ⟨z, hz0, hz⟩ := generic Q F0
  obtain ⟨k, hk⟩ := F8.exists_mem_closedChamber Q.cs z
  let g' : Q.G := F52.Shared.phiD Q Φ.δ Φ.col.1 k * g * k⁻¹
  have hg' : ∀ y, Φ.D (rp Q g' y) = rp Q k (Φ.D (rp Q g (rp Q k⁻¹ y))) := by
    intro y
    simp only [g']
    rw [rp_mul, rp_mul, phi_rp, D_D]
  have base := Φ.twist_normal g' (rp Q k z) (by rw [hg', rp_inv, (mF z).1 hz0]) (fun h hh y hy => by
      have h1 : rp Q k⁻¹ y ∈ F0 := by
        rw [mF]
        have h2 := congrArg (rp Q k⁻¹) ((hg' y).symm.trans hy)
        rwa [rp_inv] at h2
      have h3 := hz (k⁻¹ * (h * k)) (by rw [rp_mul, rp_mul, hh, rp_inv]) _ h1
      rw [rp_mul, rp_mul, rp_inv'] at h3
      have h4 := congrArg (rp Q k) h3
      rwa [rp_inv', rp_inv'] at h4) (fun i => hk i)
  -- back to `g`
  have hvQ : ∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun s hs v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv
  have ainv : ∀ (k : Q.G) (p : CPFVtx Q.B), act Q.cs k⁻¹ (act Q.cs k p) = p := fun k p => by
    cases p with | mk r y => exact congrArg (CPFVtx.mk r) (rp_inv k y)
  have h := HXBRGAux.shellable_orbit_image (cpf Q.cs Q.chi) (fun p => F18.dact Φ.δ (act Q.cs g' p)) (fun p => F18.dact Φ.δ (act Q.cs g p)) (act Q.cs k⁻¹) {v | v ∈ verts (cpf Q.cs Q.chi)}
    hvQ (fun s hs v hv => Φ.dact_vert (F52.Shared.act_mem_verts Q g' (hvQ s hs v hv))) (fun p _ p' _ e => by
      have := congrArg (act Q.cs k) e
      have hh : ∀ p : CPFVtx Q.B, act Q.cs k (act Q.cs k⁻¹ p) = p := fun p => by have := ainv k⁻¹ p; rwa [inv_inv] at this
      rwa [hh, hh] at this) (fun s hs p hp => by
      change (⟨Φ.D p.root, Φ.D (rp Q g (rp Q k⁻¹ p.pt))⟩ : CPFVtx Q.B) = ⟨Φ.D p.root, rp Q k⁻¹ (Φ.D (rp Q g' p.pt))⟩
      rw [hg', rp_inv]) base
  have him : (cpf Q.cs Q.chi).image (Finset.image (act Q.cs k⁻¹)) = cpf Q.cs Q.chi := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun s hs => F16.CpfApi.act_mem_cpf Q.cs Q.chi s hs k⁻¹) (le_of_eq (Finset.card_image_of_injective _ (Finset.image_injective ?_)).symm)
    intro p p' e
    have := congrArg (act Q.cs k) e
    have hh : ∀ p : CPFVtx Q.B, act Q.cs k (act Q.cs k⁻¹ p) = p := fun p => by have := ainv k⁻¹ p; rwa [inv_inv] at this
    rwa [hh, hh] at this
  rwa [him] at h

/-- if the involution of the fold is the opposition and `h` is even, then each row `Rot(j, u)` with `2 j` divisible by `h + 2` is pure and
shellable. -/
theorem half_row (hopp : Φ.δ = HXRF.U01Aux.oppPerm Q) (heven : Even Q.chi.order) (j : ℕ) (hj : Q.chi.order + 2 ∣ 2 * j) (u : Q.G) :
    SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) := by
  by_cases h0 : Q.chi.order + 2 ∣ j
  · exact row_trivial Q j h0 u
  -- `j` is half of `h + 2` up to whole turns
  have hmod : j % (Q.chi.order + 2) = (Q.chi.order + 2) / 2 := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨c, hc⟩ := hj
    have h1 : j = (m + 1) * c := by have : 2 * j = 2 * ((m + 1) * c) := by rw [hc, hm]; ring
                                    omega
    have hodd : c % 2 = 1 := by
      by_contra h2
      obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
      exact h0 ⟨c', by rw [h1, hm]; ring⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' + 1 := ⟨c / 2, by omega⟩
    rw [h1, hm, show (m + 1) * (2 * c' + 1) = (m + 1) + (m + m + 2) * c' by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  let w0 := longest Q.cs Set.univ
  let g : Q.G := F52.Shared.phiD Q Φ.δ Φ.col.1 w0 * u
  have key : ∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, F18.dact Φ.δ (act Q.cs g v) = (Rx Q.chi)^[j] (act Q.cs u v) := by
    intro s hs v hv
    have hv' := F52.Shared.act_mem_verts Q u (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv)
    rw [F52.Shared.rx_iter_mod Q j hv', hmod, HXRF.U01Aux.Rx_pow_half_succ Q heven hv', ← hopp]
    change (⟨Φ.D v.root, Φ.D (rp Q g v.pt)⟩ : CPFVtx Q.B) = ⟨Φ.D v.root, rp Q w0 (Φ.D (rp Q u v.pt))⟩
    simp only [g]
    rw [rp_mul, phi_rp, D_D]
  have h1 := Φ.twist_row g
  rwa [HXL85CYC.orbitC_congr _ _ _ key] at h1

end Fold
end L85Row

/-! ### Type B: the rows -/

namespace L85Row

open F16 F18 HXL85CYC TA DICTA

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TB

variable {m : ℕ} {V W : Type} [Group V] [Finite V] [Group W] [Finite W] (cA : CoxeterSystem (CoxeterMatrix.A (2 * m + 1)) V) {cB : CoxeterSystem (CoxeterMatrix.B (m + 1)) W} (χ : Bicolouring cB)

/-- the coloured system of type `A_(2m+1)` above -/
@[reducible] def QA : CoxFactor := ⟨Fin (2 * m + 1), CoxeterMatrix.A (2 * m + 1), V, cA, FOLDB.up cA χ, path_irreducible (by omega)⟩
/-- the coloured system of type `B_(m+1)` -/
@[reducible] def QB : CoxFactor := ⟨Fin (m + 1), CoxeterMatrix.B (m + 1), W, cB, χ, FOLDB.irrB m⟩

/-- the diagram symmetry -/
def tP (m : ℕ) : Equiv.Perm (Fin (2 * m + 1)) := ⟨FOLDB.tw m, FOLDB.tw m, fun i => by ext; simp only [FOLDB.tw]; omega, fun i => by ext; simp only [FOLDB.tw]; omega⟩

theorem fn_tw (i : Fin (2 * m + 1)) : FOLDB.fn m (FOLDB.tw m i) = FOLDB.fn m i := by ext; simp only [FOLDB.fn, FOLDB.tw]; omega

theorem tw_mat (i j : Fin (2 * m + 1)) : CoxeterMatrix.A (2 * m + 1) (FOLDB.tw m i) (FOLDB.tw m j) = CoxeterMatrix.A (2 * m + 1) i j := by
  rw [FOLDB.entryA, FOLDB.entryA]
  have h1 : FOLDB.tw m i = FOLDB.tw m j ↔ i = j := by rw [Fin.ext_iff, Fin.ext_iff]; simp only [FOLDB.tw]; omega
  have h2 : ((FOLDB.tw m j : ℕ) + 1 = FOLDB.tw m i ∨ (FOLDB.tw m i : ℕ) + 1 = FOLDB.tw m j) ↔ ((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) := by simp only [FOLDB.tw]; omega
  simp only [h1, h2]

theorem tw_orth (i : Fin (2 * m + 1)) (h : FOLDB.tw m i ≠ i) : CoxeterMatrix.A (2 * m + 1) i (FOLDB.tw m i) = 2 := by
  have h' : (FOLDB.tw m i).val ≠ i.val := fun e => h (Fin.ext e)
  rw [FOLDB.entryA, ite_eq_right (fun e => h' (congrArg Fin.val e).symm), ite_eq_right (by simp only [FOLDB.tw] at h' ⊢; omega)]

theorem tw_fib (i j : Fin (2 * m + 1)) : FOLDB.fn m j = FOLDB.fn m i ↔ (j = i ∨ j = FOLDB.tw m i) := by
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; simp only [FOLDB.fn, FOLDB.tw]; omega

theorem tw_sc (i : Fin (2 * m + 1)) : FOLDB.sc m (FOLDB.tw m i) = FOLDB.sc m i := by
  unfold FOLDB.sc
  have : (FOLDB.tw m i).val = m ↔ i.val = m := by simp only [FOLDB.tw]; omega
  simp only [this]

theorem tw_gram (k : Fin (m + 1)) (j : Fin (2 * m + 1)) :
    FOLDB.sc m j * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m + 1)) (simpleRoot k) (simpleRoot (FOLDB.fn m j)) =
      ∑ i ∈ Finset.univ.filter (fun i => FOLDB.fn m i = k), FOLDB.sc m i * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2 * m + 1)) (simpleRoot i) (simpleRoot j) := by
  have h := FOLDB.form_pr k (simpleRoot j)
  rwa [FOLDB.pr_simple, map_smul, smul_eq_mul] at h

/-- **`A_(2m+1)` folds to `B_(m+1)`** -/
noncomputable def foldB : Fold (QA cA χ) (QB χ) where
  δ := tP m
  π := FOLDB.fn m
  sc := FOLDB.sc m
  col := ⟨fun i j => tw_mat i j, fun i => congrArg χ.colour (fn_tw i)⟩
  inv := fun i => (tP m).left_inv i
  orth := fun i h => tw_orth i h
  fib := fun i j => tw_fib i j
  surj := fun k => ⟨FOLDB.lo m k, FOLDB.fn_lo k⟩
  colr := fun i => rfl
  scpos := FOLDB.sc_pos
  scd := fun i => tw_sc i
  gram := fun k j => by convert tw_gram k j
  ord := by
    change χ.order = (FOLDB.up cA χ).order
    rw [FOLDB.order_B cA χ, typeA_order _ (by omega)]

/-- the involution on vectors -/
theorem foldB_D (i : Fin (2 * m + 1)) : (foldB cA χ).D (simpleRoot i : Fin (2 * m + 1) →₀ ℝ) = (simpleRoot (FOLDB.tw m i) : Fin (2 * m + 1) →₀ ℝ) := Fold0.D_simple (foldB cA χ).toFold0 i

/-! the involution on the polygon: the half turn with the reversal of the tokens -/

/-- the reversal of the tokens -/
def rv (n : ℕ) : Equiv.Perm (Fin (n + 1)) := Fin.revPerm

theorem coords_D (v : Fin (2 * m + 1) →₀ ℝ) (z : Fin (2 * m + 1 + 1)) : edgeCoordinates (2 * m + 1) ((foldB cA χ).D v) (rv _ z).val = -edgeCoordinates (2 * m + 1) v z.val := by
  have key : ∀ i : Fin (2 * m + 1), edgeCoordinates (2 * m + 1) ((foldB cA χ).D (simpleRoot i)) (rv _ z).val = -edgeCoordinates (2 * m + 1) (simpleRoot i) z.val := by
    intro i
    rw [foldB_D, coords_simple, coords_simple]
    have hz := z.isLt; have hi := i.isLt
    have h1 : (rv (2 * m + 1) z).val = 2 * m + 1 - z.val := by change (Fin.rev z).val = _; rw [Fin.val_rev]; omega
    rw [h1]
    simp only [edge, vertex, Pi.sub_apply, FOLDB.tw]
    split_ifs <;> first | omega | norm_num
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]; ring
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot]
    rw [H, map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
    rw [key j]; simp

theorem rv_rv (n : ℕ) (z : Fin (n + 1)) : rv n (rv n z) = z := Fin.rev_rev z

theorem D_pt (S : Finset (Fin (2 * m + 1 + 1))) : (foldB cA χ).D (pt S) = -pt (S.image (rv _)) := by
  apply vec_ext; intro z
  have h := coords_D cA χ (pt S) (rv _ z)
  rw [rv_rv] at h
  refine h.trans ?_
  rw [map_neg, Pi.neg_apply, coords_pt (by omega), coords_pt (by omega), Finset.card_image_of_injective _ (rv _).injective]
  congr 3
  rw [eq_iff_iff, Finset.mem_image]
  exact ⟨fun h => ⟨_, h, rv_rv _ z⟩, fun ⟨y, h1, h2⟩ => by rw [← h2, rv_rv]; exact h1⟩

/-- the token cycle after half a period -/
theorem zF_half (P : ℕ) (x : ℤ) : zF P (2 * m + 1) (x + (m + 1)) = rv _ (zF P (2 * m + 1) x) := by
  obtain ⟨r, q, h1, h2⟩ := residue (2 * m + 1) x
  apply Fin.ext
  change zeta P (2 * m + 1) (x + (m + 1)) = (Fin.rev (zF P (2 * m + 1) x)).val
  rw [Fin.val_rev]
  change _ = 2 * m + 1 + 1 - (zeta P (2 * m + 1) x + 1)
  rw [zeta_of q h1 h2]
  by_cases h : r ≤ m
  · rw [zeta_of (r := r + (m + 1)) q (by rw [h1]; push_cast; ring) (by omega)]
    split_ifs <;> omega
  · rw [zeta_of (r := r - (m + 1)) (q + 1) (by rw [h1, Nat.cast_sub (by omega)]; push_cast; ring) (by omega)]
    split_ifs <;> omega

theorem D_udiff (a b : ℤ) : (foldB cA χ).D (uvec (wp (FOLDB.up cA χ)) (2 * m + 1) a - uvec (wp (FOLDB.up cA χ)) (2 * m + 1) b) =
    -(uvec (wp (FOLDB.up cA χ)) (2 * m + 1) (a + (m + 1)) - uvec (wp (FOLDB.up cA χ)) (2 * m + 1) (b + (m + 1))) := by
  apply vec_ext; intro z
  have h := coords_D cA χ (uvec (wp (FOLDB.up cA χ)) (2 * m + 1) a - uvec (wp (FOLDB.up cA χ)) (2 * m + 1) b) (rv _ z)
  rw [rv_rv] at h
  refine h.trans ?_
  rw [map_neg, Pi.neg_apply, coords_udiff, coords_udiff]
  have e : ∀ x : ℤ, (rv (2 * m + 1) z).val = zeta (wp (FOLDB.up cA χ)) (2 * m + 1) x ↔ z.val = zeta (wp (FOLDB.up cA χ)) (2 * m + 1) (x + (m + 1)) := by
    intro x
    have h1 := zF_half (m := m) (wp (FOLDB.up cA χ)) x
    constructor
    · intro h2
      have h3 : rv _ z = zF (wp (FOLDB.up cA χ)) (2 * m + 1) x := Fin.ext h2
      rw [← h3, rv_rv] at h1
      exact (congrArg Fin.val h1).symm
    · intro h2
      have h3 : z = zF (wp (FOLDB.up cA χ)) (2 * m + 1) (x + (m + 1)) := Fin.ext h2
      rw [h3, h1, rv_rv]; rfl
  congr 1
  split_ifs <;> simp only [edge, vertex, Pi.sub_apply, e]

theorem D_lb (x : ℤ) (L : ℕ) : (foldB cA χ).D (lb (FOLDB.up cA χ) x L) = lb (FOLDB.up cA χ) (x + (m + 2)) L ∧ sg (FOLDB.up cA χ) (x + (m + 2)) L = -sg (FOLDB.up cA χ) x L := by
  have hz : zz (2 * m + 1) (kap (FOLDB.up cA χ)) (x + (m + 2)) L = zz (2 * m + 1) (kap (FOLDB.up cA χ)) x L - 1 := by
    have h := zz_spec (n := 2 * m + 1) (kap (FOLDB.up cA χ)) x L
    rw [zz_iff]; push_cast at h ⊢; constructor <;> linarith [h.1, h.2]
  constructor
  · unfold lb
    rw [hz, npow_pred, neg_smul]
    have h := D_udiff cA χ (x + zz (2 * m + 1) (kap (FOLDB.up cA χ)) x L) (x + L + zz (2 * m + 1) (kap (FOLDB.up cA χ)) x L - 1)
    refine (map_smul (foldB cA χ).D _ _).trans ?_
    rw [h, smul_neg]
    congr 4 <;> ring
  · unfold sg; rw [hz, npow_pred]; ring

/-- the involution on the sides -/
theorem sh_D {p : CPFVtx (Fin (2 * m + 1))} {x : ℤ} {L : ℕ} {S : Finset (Fin (2 * m + 1 + 1))} (h : Sh (FOLDB.up cA χ) p x L S) :
    Sh (FOLDB.up cA χ) (dact (tP m) p) (x + (m + 2)) L (S.image (rv _)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [Finset.card_image_of_injective _ (rv _).injective]; exact h1, h2, h3, ?_⟩
  obtain ⟨e1, e2⟩ := D_lb cA χ x L
  rw [h4]
  change (⟨(foldB cA χ).D _, (foldB cA χ).D (sg (FOLDB.up cA χ) x L • pt S)⟩ : CPFVtx (Fin (2 * m + 1))) = _
  rw [e1, e2]
  congr 1
  refine (map_smul (foldB cA χ).D _ _).trans ?_
  rw [D_pt, smul_neg, neg_smul]

/-- a lift commutes with the reversal of the tokens -/
theorem comm_rv {u : V} {q : Equiv.Perm (Fin (2 * m + 1 + 1))} (hu : (foldB cA χ).Cm u) (hq : Act cA u q) : Commute q (rv _) := by
  apply Equiv.ext; intro z
  change q (rv _ z) = rv _ (q z)
  -- compare the coordinates of one point
  have h1 := hq ((foldB cA χ).D (pt {z})) (rv _ z)
  have h2 := coords_D cA χ (F16.CoxeterSystem.geometricRepresentation cA u (pt {z})) (rv _ (q (rv _ z)))
  have h3 := hu (pt {z})
  have h4 := coords_D cA χ (pt {z}) z
  rw [rv_rv] at h2
  have h5 : edgeCoordinates (2 * m + 1) (F16.CoxeterSystem.geometricRepresentation cA u (pt {z})) (rv _ (q (rv _ z))).val = edgeCoordinates (2 * m + 1) (pt {z}) z.val := by
    have h6 : edgeCoordinates (2 * m + 1) ((foldB cA χ).D (F16.CoxeterSystem.geometricRepresentation cA u (pt {z}))) (q (rv _ z)).val = edgeCoordinates (2 * m + 1) ((foldB cA χ).D (pt {z})) (rv _ z).val :=
      (congrArg (fun v => edgeCoordinates (2 * m + 1) v (q (rv _ z)).val) h3).trans h1
    rw [h4] at h6
    exact neg_injective (h2.symm.trans h6)
  rw [act_pt (by omega) hq, coords_pt (by omega), coords_pt (by omega), Finset.card_image_of_injective _ q.injective] at h5
  simp only [Finset.image_singleton, Finset.mem_singleton, ite_true] at h5
  by_contra hne
  have : ¬ rv _ (q (rv _ z)) = q z := fun h => hne (by rw [← h, rv_rv])
  rw [ite_eq_right this] at h5
  linarith

end TB

open TB in

theorem rowsB {m : ℕ} {W : Type} [Group W] [Finite W] {cB : CoxeterSystem (CoxeterMatrix.B (m + 1)) W} (χ : Bicolouring cB) (j : ℕ) (w : W) :
    SHL.Shellable (orbitC (cpf cB χ) fun v => (Rx χ)^[j] (act cB w v)) := by
  classical
  let V := (CoxeterMatrix.A (2 * m + 1)).Group
  let cA : CoxeterSystem (CoxeterMatrix.A (2 * m + 1)) V := (CoxeterMatrix.A (2 * m + 1)).toCoxeterSystem
  have hfin : Finite V := FOLDB.finite_A cA
  let Φ := foldB cA χ
  have hn : 0 < 2 * m + 1 := by omega
  obtain ⟨u, hu⟩ := Φ.ab_ex w
  obtain ⟨q, hq⟩ := act_ex (cs := cA) u
  have hM : 0 < (m + 2).gcd j := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨q', hq'⟩ : (m + 2).gcd j ∣ m + 2 := Nat.gcd_dvd_left _ _
  obtain ⟨j', hj'⟩ : (m + 2).gcd j ∣ j := Nat.gcd_dvd_right _ _
  have hco : Nat.Coprime q' j' := by
    have h := Nat.coprime_div_gcd_div_gcd hM
    rwa [Nat.div_eq_of_eq_mul_right hM hq', Nat.div_eq_of_eq_mul_right hM hj'] at h
  set M := (m + 2).gcd j with hMd
  have hq0 : 1 ≤ q' := by rcases Nat.eq_zero_or_pos q' with h | h; · rw [h] at hq'; omega
                          · exact h
  have hN : 2 * m + 1 + 3 = M * (2 * q') := by rw [show M * (2 * q') = 2 * (M * q') by ring, ← hq']; ring
  obtain ⟨y, x, hxy⟩ := Nat.isCoprime_iff_coprime.2 hco
  obtain ⟨b1, b2⟩ := rot_bij (QA cA χ) j u
  have hit : ∀ (k : ℕ) (p : CPFVtx (Fin (2 * m + 1))), p ∈ verts (cpf cA (FOLDB.up cA χ)) → ∀ {x : ℤ} {L : ℕ} {S : Finset (Fin (2 * m + 1 + 1))}, Sh (FOLDB.up cA χ) p x L S →
      Sh (FOLDB.up cA χ) ((Rx (FOLDB.up cA χ))^[k] p) (x + k) L S := by
    intro k
    induction k with
    | zero => intro p _ x L S h; simpa using h
    | succ k ih =>
      intro p hp x L S h
      rw [Function.iterate_succ_apply']
      have := sh_rx hn (F52.Shared.rx_iter_mem_verts (QA cA χ) k hp) (ih p hp h)
      convert this using 1; push_cast; ring
  have J := modelA (u := q) (ν := rv _) (q' := (q' : ℤ)) (j' := (j' : ℤ)) (T₁ := fun v => (Rx (FOLDB.up cA χ))^[j] (act cA u v)) (T₂ := dact (tP m)) (FOLDB.up cA χ) hn hN hM (by omega)
    ⟨x, y, 0, by linear_combination hxy⟩ (comm_rv cA χ hu.1 hq)
    (fun p hp => ⟨b1 p hp, fun {x L S} h => by
      have h1 := hit j _ (AP (Q := QA cA χ) u ⟨p, hp⟩).2 (sh_act hn h hq)
      have h2 : ((M : ℤ) * j') = j := by exact_mod_cast hj'.symm
      rw [h2]; exact h1⟩) b2
    (fun p hp => ⟨F52.Shared.dact_mem_verts (QA cA χ) Φ.col hp, fun {x L S} h => by
      have h2 : ((M : ℤ) * q') = m + 2 := by exact_mod_cast hq'.symm
      rw [h2]; exact sh_D cA χ h⟩)
    (fun p _ p' _ h => by
      exact (Fold.dact_dact (Φ := Φ) p).symm.trans ((congrArg (dact (tP m)) h).trans (Fold.dact_dact (Φ := Φ) p')))
  obtain ⟨t, a, Ψ, h1, P⟩ := J.rows (fun F _ => lt_of_le_of_lt (Finset.card_le_univ F) (by rw [Fintype.card_fin]; omega))
  obtain ⟨Ψ', P'⟩ := Fold.pack_fold (Φ := Φ) hu P
  exact (P'.shell h1 (by omega)).1

end L85Row

/-! ### Rows with long label orbits; the half turn when `-1` is in the group -/

namespace L85Row

open F16 F18 HXL85CYC
open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- a complex whose faces have at most one vertex is pure and shellable -/
theorem shell_dim0 {V : Type} [LinearOrder V] (K : Finset (Finset V)) (h0 : ∅ ∈ K) (h1 : ∀ s ∈ K, s.card ≤ 1) : SHL.Shellable K := by
  classical
  by_cases hK : K = {∅}
  · refine (L85Punct.Pu.crit K {∅} (Finset.singleton_nonempty _) (fun s => ?_) 0 (by simp) (fun _ => []) (by simp)).1
    rw [hK]; simp
  · let Φ := K.erase ∅
    have mΦ : ∀ s, s ∈ Φ ↔ s ∈ K ∧ ∃ v, s = {v} := by
      intro s
      simp only [Φ, Finset.mem_erase]
      constructor
      · rintro ⟨h2, h3⟩
        have : s.card = 1 := le_antisymm (h1 s h3) (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h2))
        exact ⟨h3, Finset.card_eq_one.1 this⟩
      · rintro ⟨h2, v, rfl⟩; exact ⟨Finset.singleton_ne_empty v, h2⟩
    have hne : Φ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hK
      ext s; rw [Finset.mem_singleton]
      constructor
      · intro hs; by_contra h2
        have h3 : s ∈ Φ := Finset.mem_erase.2 ⟨h2, hs⟩
        rw [h] at h3; exact absurd h3 (Finset.notMem_empty _)
      · rintro rfl; exact h0
    let ε := Φ.equivFin
    let key : Finset V → List ℕ := fun s => if hs : s ∈ Φ then [(ε ⟨s, hs⟩).val] else []
    have hkey : ∀ s (hs : s ∈ Φ), key s = [(ε ⟨s, hs⟩).val] := fun s hs => dite_eq_left hs
    refine (L85Punct.Pu.crit K Φ hne (fun s => ?_) 1 (fun f hf => by obtain ⟨_, v, rfl⟩ := (mΦ f).1 hf; exact Finset.card_singleton v) key ?_).1
    · constructor
      · intro hs
        by_cases h2 : s = ∅
        · obtain ⟨f, hf⟩ := hne; exact ⟨f, hf, by rw [h2]; exact Finset.empty_subset _⟩
        · exact ⟨s, Finset.mem_erase.2 ⟨h2, hs⟩, Finset.Subset.rfl⟩
      · rintro ⟨f, hf, hs⟩
        obtain ⟨h2, v, rfl⟩ := (mΦ f).1 hf
        rcases Finset.subset_singleton_iff.1 hs with rfl | rfl
        · exact h0
        · exact h2
    · intro H f hf g hg hHf hHg hfg
      obtain ⟨_, v, rfl⟩ := (mΦ f).1 hf
      obtain ⟨_, w, rfl⟩ := (mΦ g).1 hg
      have hvw : v ≠ w := fun h => hfg (by rw [h])
      have hH : H = ∅ := by
        rcases Finset.subset_singleton_iff.1 hHf with h | h
        · exact h
        · rw [h] at hHg; exact absurd (Finset.mem_singleton.1 (hHg (Finset.mem_singleton_self v))) hvw
      subst hH
      have hne' : (ε ⟨{v}, hf⟩).val ≠ (ε ⟨{w}, hg⟩).val := fun h => hfg (congrArg Subtype.val (ε.injective (Fin.ext h)))
      rcases lt_or_gt_of_ne hne' with h | h
      · refine .inr ⟨{v}, hf, Finset.empty_subset _, ?_, w, Finset.mem_singleton_self w, fun c hc hcw => absurd (Finset.mem_singleton.1 hc) hcw⟩
        rw [hkey _ hf, hkey _ hg]; exact List.Lex.rel h
      · refine .inl ⟨{w}, hg, Finset.empty_subset _, ?_, v, Finset.mem_singleton_self v, fun c hc hcw => absurd (Finset.mem_singleton.1 hc) hcw⟩
        rw [hkey _ hf, hkey _ hg]; exact List.Lex.rel h

/-- a power of the rotation that fixes a label is a multiple of `(h + 2) / 2` -/
theorem fix_label (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {k : ℕ} (h : (Rphi Q.chi)^[k] a = a) : Q.chi.order + 2 ∣ 2 * k := by
  obtain ⟨l, ⟨h1, h2⟩, hu⟩ := (levL Q).2.1 a ha
  have h3 := F47.Shared.lev_iterate Q.cs Q.chi (levL Q) h1 h2 k
  rw [h] at h3
  have hlt := Nat.mod_lt (l + 2 * k) (show 0 < Q.chi.order + 2 by omega)
  have h4 := hu _ ⟨by omega, h3⟩
  have h5 : (l + 2 * k) % (Q.chi.order + 2) = (l + 0) % (Q.chi.order + 2) := by rw [h4, add_zero, Nat.mod_eq_of_lt (by omega)]
  have h6 : l + 2 * k ≡ l + 0 [MOD Q.chi.order + 2] := h5
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' l h6)

/-- if no power `(R^j)^r` with `1 ≤ r` and `2 r ≤ n` can fix a label, then each face of the row has at most one vertex. -/
theorem row_long (Q : CoxFactor) (j : ℕ) (hj : ∀ r, 1 ≤ r → 2 * r ≤ Fintype.card Q.B → ¬ Q.chi.order + 2 ∣ 2 * (j * r)) (u : Q.G) :
    SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) := by
  classical
  set T : CPFVtx Q.B → CPFVtx Q.B := fun v => (Rx Q.chi)^[j] (act Q.cs u v) with hT
  have hcx := F16.CpfApi.cpf_isComplex Q.cs Q.chi
  have hv : ∀ {s : Finset (CPFVtx Q.B)}, s ∈ cpf Q.cs Q.chi → ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun hs v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv
  have rootT : ∀ v, (T v).root = (Rphi Q.chi)^[j] v.root := fun v => F52.Shared.rx_iter_root Q j (act Q.cs u v)
  have rootTk : ∀ k v, (T^[k] v).root = (Rphi Q.chi)^[j * k] v.root := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; rw [Function.iterate_succ_apply', rootT, ih, ← Function.iterate_add_apply]; congr 1; ring
  -- an invariant nonempty face has more than `n / 2` vertices
  have big : ∀ s ∈ cpf Q.cs Q.chi, s.Nonempty → s.image T = s → Fintype.card Q.B < 2 * s.card := by
    intro s hs ⟨p, hp⟩ hsT
    have hit : ∀ k, T^[k] p ∈ s := by
      intro k
      induction k with
      | zero => exact hp
      | succ k ih => rw [Function.iterate_succ_apply']; exact hsT ▸ Finset.mem_image_of_mem T ih
    by_contra hc
    have hcard : s.card < (Finset.range (s.card + 1)).card := by rw [Finset.card_range]; omega
    obtain ⟨k, hk, k', hk', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => hit k)
    have key : ∀ k k', k < k' → k' ≤ s.card → T^[k] p = T^[k'] p → False := by
      intro k k' hlt hle he
      have h1 := congrArg CPFVtx.root he
      rw [rootTk, rootTk] at h1
      have h2 : j * k' = j * k + j * (k' - k) := by rw [← Nat.mul_add]; congr 1; omega
      rw [h2, Function.iterate_add_apply] at h1
      have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi p).1 (hv hs p hp)).1
      have h3 := rphi_inj Q (j * k) ha (rphi_mem Q ha _) h1
      exact hj (k' - k) (by omega) (by omega) (fix_label Q ha h3.symm)
    have hk := Finset.mem_range.1 hk; have hk' := Finset.mem_range.1 hk'
    rcases lt_or_gt_of_ne hne with h | h
    · exact key k k' h (by omega) he
    · exact key k' k h (by omega) he.symm
  refine shell_dim0 _ ?_ ?_
  · refine F16.OrbitApi.mem_orbitC_iff.2 ⟨Finset.empty_subset _, ?_⟩
    rw [Finset.biUnion_empty]; exact hcx.1
  · intro A hA
    obtain ⟨h1, h2⟩ := F16.OrbitApi.mem_orbitC_iff.1 hA
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    obtain ⟨a1, a2, a3, a4⟩ := F16.OrbitApi.mem_atoms_iff.1 (HXL85CYC.mem_atomsA.1 (h1 ha))
    obtain ⟨b1, b2, b3, b4⟩ := F16.OrbitApi.mem_atoms_iff.1 (HXL85CYC.mem_atomsA.1 (h1 hb))
    have hsub : a.val ∪ b.val ⊆ A.biUnion AtomOf.val := Finset.union_subset (Finset.subset_biUnion_of_mem _ ha) (Finset.subset_biUnion_of_mem _ hb)
    have hU := hcx.2 _ h2 _ hsub
    have hdis : Disjoint a.val b.val := by
      by_contra hd
      rw [Finset.not_disjoint_iff] at hd
      obtain ⟨p, hp, hp'⟩ := hd
      have hUT : (a.val ∪ b.val).image T = a.val ∪ b.val := by rw [Finset.image_union, a3, b3]
      have hi : (a.val ∩ b.val).image T = a.val ∩ b.val := by
        rw [Finset.image_inter_of_injOn _ _ (by rw [← Finset.coe_union]; exact F16.OrbitApi.injOn_of_image_eq hUT), a3, b3]
      have hne : (a.val ∩ b.val).Nonempty := ⟨p, Finset.mem_inter.2 ⟨hp, hp'⟩⟩
      have hm := hcx.2 _ a1 _ (Finset.inter_subset_left (s₂ := b.val))
      have e1 := a4 _ hm Finset.inter_subset_left hne hi
      have e2 := b4 _ hm Finset.inter_subset_right hne hi
      have : a.val = b.val := e1.symm.trans e2
      cases a; cases b; exact hab (congrArg AtomOf.mk this)
    have c1 := big _ a1 a2 a3
    have c2 := big _ b1 b2 b3
    have c3 : (a.val ∪ b.val).card ≤ Fintype.card Q.B := by
      obtain ⟨f, hf, w, hw⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).1 hU
      refine le_trans ?_ (F60.gamma_pure Q.cs Q.chi f hf).1
      rw [← Finset.card_image_of_injOn (F16.CpfApi.cpf_root_injOn Q.cs Q.chi _ hU)]
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨c, hc, rfl⟩ := (hw p).1 hp
      exact hc
    rw [Finset.card_union_of_disjoint hdis] at c3
    omega

theorem half_one (Q : CoxFactor) (hopp : HXRF.U01Aux.oppPerm Q = 1) (j : ℕ) (hj : Q.chi.order + 2 ∣ 2 * j) (u : Q.G) :
    SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) := by
  by_cases h0 : Q.chi.order + 2 ∣ j
  · exact row_trivial Q j h0 u
  have heven : Even Q.chi.order := by
    by_contra h
    have hodd := Nat.not_even_iff_odd.1 h
    have hco : Nat.Coprime (Q.chi.order + 2) 2 := by
      rw [Nat.coprime_two_right]
      exact hodd.add_even even_two
    exact h0 (hco.dvd_of_dvd_mul_left hj)
  have hmod := half_mod heven hj h0
  let w0 := longest Q.cs Set.univ
  refine (row_iff (g := AP (w0 * u)) fun v hv => ?_).1 (row_id (w0 * u))
  have hv' := F52.Shared.act_mem_verts Q u hv
  rw [F52.Shared.rx_iter_mod Q j hv', hmod, HXRF.U01Aux.Rx_pow_half_succ Q heven hv', hopp, F52.Shared.dact_one]
  change (⟨v.root, rp Q (w0 * u) v.pt⟩ : CPFVtx Q.B) = ⟨v.root, rp Q w0 (rp Q u v.pt)⟩
  rw [rp_mul]
where
  half_mod {h j : ℕ} (heven : Even h) (hj : h + 2 ∣ 2 * j) (h0 : ¬ h + 2 ∣ j) : j % (h + 2) = (h + 2) / 2 := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨c, hc⟩ := hj
    have h1 : j = (m + 1) * c := by have : 2 * j = 2 * ((m + 1) * c) := by rw [hc, hm]; ring
                                    omega
    have hodd : c % 2 = 1 := by
      by_contra h2
      obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
      exact h0 ⟨c', by rw [h1, hm]; ring⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' + 1 := ⟨c / 2, by omega⟩
    rw [h1, hm, show (m + 1) * (2 * c' + 1) = (m + 1) + (m + m + 2) * c' by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- the half turn in one statement: `h` odd, or the opposition is trivial, or the opposition is the involution of a fold -/
theorem half_all (Q : CoxFactor) (hopp : Even Q.chi.order → HXRF.U01Aux.oppPerm Q = 1 ∨ ∃ (Q' : CoxFactor) (Φ : Fold Q Q'), Φ.δ = HXRF.U01Aux.oppPerm Q) (j : ℕ) (hj : Q.chi.order + 2 ∣ 2 * j) (u : Q.G) :
    SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) := by
  by_cases he : Even Q.chi.order
  · rcases hopp he with h | ⟨Q', Φ, h⟩
    · exact half_one Q h j hj u
    · exact Φ.half_row h he j hj u
  · have hodd := Nat.not_even_iff_odd.1 he
    have hco : Nat.Coprime (Q.chi.order + 2) 2 := by
      rw [Nat.coprime_two_right]
      exact hodd.add_even even_two
    exact row_trivial Q j (hco.dvd_of_dvd_mul_left hj) u

end L85Row

/-! ### Coxeter numbers from a table of coordinates -/

namespace L85Row

open F16 F18 HXL85CYC
open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace Num

/-- numbers `a + b θ`, `θ² = p θ + q` -/
abbrev R := ℤ × ℤ
/-- the product with `θ` -/
def th (p q : ℤ) (x : R) : R := (q * x.2, x.1 + p * x.2)
/-- `-2 (α_i, α_k)` times `x`, from the entry of the Coxeter matrix (2, 3, or the one other entry of the type) -/
def mc (p q : ℤ) (m : ℕ) (x : R) : R := if m = 2 then 0 else if m = 3 then x else th p q x
/-- the product of the simple reflections of one class -/
def step {n : ℕ} (p q : ℤ) (M : Fin n → Fin n → ℕ) (col : Fin n → Bool) (b : Bool) (v : Fin n → R) (i : Fin n) : R :=
  if col i = b then -v i + ∑ k, (if k = i then 0 else mc p q (M i k) (v k)) else v i
/-- one step of the Coxeter element -/
def C {n : ℕ} (p q : ℤ) (M : Fin n → Fin n → ℕ) (col : Fin n → Bool) (v : Fin n → R) : Fin n → R := step p q M col false (step p q M col true v)

variable {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {p q : ℤ} {θ : ℝ}

/-- the vector with the coordinates `v` -/
noncomputable def vec (θ : ℝ) (v : Fin n → R) : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (v i).1 + (v i).2 * θ

theorem vec_apply (v : Fin n → R) (i : Fin n) : vec θ v i = (v i).1 + (v i).2 * θ := rfl

theorem form_exp (i : Fin n) (x : Fin n →₀ ℝ) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = ∑ k, x k * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Finsupp.add_apply]; ring
  | single j r =>
    have H : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
    rw [H, map_smul, smul_eq_mul]
    simp only [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp

include cs in
theorem step_spec (hθ : θ * θ = p * θ + q) (hM' : ∀ i k, i ≠ k → M i k ≠ 2 → M i k ≠ 3 → -2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) = θ)
    (col : Fin n → Bool) (b b' : Bool) (hc : ∀ i, χ.colour i = b' ↔ col i = b) (v : Fin n → R) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b') (vec θ v) = vec θ (step p q M col b v) := by
  rw [F44.Bridge.prod_apply]
  ext i
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => χ.colour k = b'), ((2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) (vec θ v)) • (simpleRoot k : Fin n →₀ ℝ)) i =
      if χ.colour i = b' then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (vec θ v) else 0 := by
    simp only [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  rw [h1, vec_apply, vec_apply]
  unfold step
  by_cases hi : col i = b
  · rw [ite_eq_left ((hc i).2 hi), ite_eq_left hi, form_exp, Finset.mul_sum]
    have h2 : ∀ k, 2 * (vec θ v k * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k)) =
        (if k = i then 2 * (((v i).1 : ℝ) + (v i).2 * θ) else 0) - ((((if k = i then (0 : R) else mc p q (M i k) (v k)).1 : ℤ) : ℝ) + ((if k = i then (0 : R) else mc p q (M i k) (v k)).2 : ℤ) * θ) := by
      intro k
      by_cases hk : k = i
      · subst hk; rw [F16.Glue.geometricForm_simpleRoot_self, vec_apply]; simp
      · rw [ite_eq_right hk, ite_eq_right hk, vec_apply]
        unfold mc
        by_cases m2 : M i k = 2
        · rw [ite_eq_left m2, F16.Glue.geometricForm_simpleRoot_simpleRoot, m2]; simp
        · by_cases m3 : M i k = 3
          · rw [ite_eq_right m2, ite_eq_left m3, F16.Glue.geometricForm_simpleRoot_simpleRoot, m3]
            rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; ring
          · rw [ite_eq_right m2, ite_eq_right m3]
            have := hM' i k (Ne.symm hk) m2 m3
            unfold th; push_cast
            linear_combination -(((v k).1 : ℝ) + (v k).2 * θ) * this - ((v k).2 : ℝ) * hθ
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  · rw [ite_eq_right (fun h => hi ((hc i).1 h)), ite_eq_right hi]; ring

def un (j : Fin n) : Fin n → R := fun i => if i = j then (1, 0) else 0

theorem vec_un (j : Fin n) : vec θ (un j) = simpleRoot j := by
  ext i; rw [vec_apply]; simp only [un, simpleRoot, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

omit [Finite W] in
/-- the colours are those of `col`, up to an exchange -/
theorem colours {cs : CoxeterSystem M W} (χ : Bicolouring cs) (o : Fin n) (col : Fin n → Bool) (hco : col o = true) (par : Fin n → Fin n)
    (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i)) : ∀ i, χ.colour i = !xor (χ.colour o) (col i) := by
  have hcol : ∀ d, ∀ i, dep i = d → χ.colour i = !xor (χ.colour o) (col i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      by_cases hio : i = o
      · subst hio; rw [hco]; cases χ.colour i <;> rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hpar i hio
        have h5 := ih _ (hi ▸ h1) (par i) rfl
        have h6 : χ.colour i ≠ χ.colour (par i) := by
          intro h
          have h7 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h3 h
          rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_eq_zero] at h7
          have h8 : M i (par i) ≠ 1 := M.off_diagonal i (par i) h3
          have h9 : M i (par i) = 0 ∨ 3 ≤ M i (par i) := by omega
          rcases h9 with h9 | h9
          · rw [h9] at h7; simp at h7
          · have h10 : (3 : ℝ) ≤ M i (par i) := by exact_mod_cast h9
            have : 0 < Real.cos (Real.pi / M i (par i)) := by
              apply Real.cos_pos_of_mem_Ioo
              constructor
              · have : 0 < Real.pi / M i (par i) := by positivity
                linarith [Real.pi_pos]
              · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                nlinarith [Real.pi_pos]
            exact this.ne' h7
        have h11 : χ.colour i = !χ.colour (par i) := by revert h6; cases χ.colour i <;> cases χ.colour (par i) <;> simp
        rw [h11, h5, h4]
        cases χ.colour o <;> cases col (par i) <;> rfl
  exact fun i => hcol _ i rfl

/-- `tab j k` are the coordinates of `c^k α_j`. `par` gives each node a neighbour of smaller depth, so the colours are those of `col`, up to an
exchange. -/
theorem order_of_table (hθ : θ * θ = p * θ + q) (hM' : ∀ i k, i ≠ k → M i k ≠ 2 → M i k ≠ 3 → -2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) = θ)
    (o : Fin n) (col : Fin n → Bool) (hco : col o = true) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i))
    (N : ℕ) (hN : 0 < N) (tab : Fin n → ℕ → Fin n → R) (t0 : ∀ j, tab j 0 = un j) (ts : ∀ j, ∀ k < N, C p q M col (tab j k) = tab j (k + 1)) (tN : ∀ j, tab j N = un j)
    (tp : ∀ r, r.Prime → r ∣ N → ∃ j i, (tab j (N / r) i).2 = (un j i).2 ∧ (tab j (N / r) i).1 ≠ (un j i).1) : χ.order = N := by
  have hcol : ∀ i, χ.colour i = !xor (χ.colour o) (col i) := colours χ o col hco par dep hpar
  -- the element: first the class of `o`, then the other one
  let c : W := χ.prod (!χ.colour o) * χ.prod (χ.colour o)
  have hc : ∀ v, F16.CoxeterSystem.geometricRepresentation cs c (vec θ v) = vec θ (C p q M col v) := by
    intro v
    change F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!χ.colour o) * χ.prod (χ.colour o)) (vec θ v) = _
    rw [map_mul, Module.End.mul_apply]
    have a1 := step_spec cs χ hθ hM' col true (χ.colour o) (fun i => by
      rw [hcol i]; cases χ.colour o <;> cases col i <;> simp) v
    rw [a1]
    exact step_spec cs χ hθ hM' col false (!χ.colour o) (fun i => by
      rw [hcol i]; cases χ.colour o <;> cases col i <;> simp) _
  have hck : ∀ j, ∀ k ≤ N, F16.CoxeterSystem.geometricRepresentation cs (c ^ k) (simpleRoot j) = vec θ (tab j k) := by
    intro j k
    induction k with
    | zero => intro _; rw [t0, vec_un, pow_zero, map_one]; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', map_mul, Module.End.mul_apply, ih (by omega), hc, ts j k (by omega)]
  have hord : orderOf c = N := by
    refine orderOf_eq_of_pow_and_pow_div_prime hN ?_ fun r hr hrN h => ?_
    · apply F16.Glue.geometricRepresentation_injective cs
      refine Fold0.lin_ext (Q := ⟨Fin n, M, W, cs, χ, ?_⟩) fun j => ?_
      · exact irr_of o par dep hpar
      · change F16.CoxeterSystem.geometricRepresentation cs (c ^ N) (simpleRoot j) = F16.CoxeterSystem.geometricRepresentation cs 1 (simpleRoot j)
        rw [hck j N le_rfl, tN, vec_un, map_one]; rfl
    · obtain ⟨j, i, h1, h2⟩ := tp r hr hrN
      have h3 := hck j (N / r) (Nat.div_le_self _ _)
      rw [h, map_one] at h3
      have h4 := DFunLike.congr_fun h3 i
      change (simpleRoot j : Fin n →₀ ℝ) i = _ at h4
      rw [← vec_un (θ := θ), vec_apply, vec_apply, h1] at h4
      exact h2 (by exact_mod_cast (add_right_cancel h4).symm)
  unfold Bicolouring.order
  rw [← hord]
  change orderOf (χ.prod true * χ.prod false) = orderOf (χ.prod (!χ.colour o) * χ.prod (χ.colour o))
  cases χ.colour o
  · rfl
  · change _ = orderOf (χ.prod false * χ.prod true)
    rw [← orderOf_inv, mul_inv_rev, ← eq_inv_of_mul_eq_one_left (F44.Bridge.prod_mul_self cs χ false), ← eq_inv_of_mul_eq_one_left (F44.Bridge.prod_mul_self cs χ true)]
where
  irr_of {n : ℕ} {M : CoxeterMatrix (Fin n)} {col : Fin n → Bool} (o : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i)) : IsIrreducible M := by
    have reach : ∀ d, ∀ i, dep i = d → (coxeterGraph M).Reachable i o := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i hi
        by_cases hio : i = o
        · rw [hio]
        · obtain ⟨h1, h2, h3, _⟩ := hpar i hio
          exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h3, .inl h2⟩)).trans (ih _ (hi ▸ h1) (par i) rfl)
    exact ⟨⟨o⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨o, fun i => (reach _ i rfl).symm⟩⟩

end Num
end L85Row

set_option maxRecDepth 100000

namespace L85Row

open F16 F18 HXL85CYC Num

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the weight of an edge -/
def wa (m : ℕ) : ℕ := if m = 1 ∨ m = 2 then 0 else if m = 3 then 1 else 3

namespace TE6

def col : Fin 6 → Bool := ![true, false, false, true, false, true]
def par : Fin 6 → Fin 6 := ![0, 3, 0, 2, 3, 4]
def dep : Fin 6 → ℕ := ![0, 3, 1, 2, 3, 4]
def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]]]
def tab (j : Fin 6) (k : ℕ) (i : Fin 6) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)
def sg (k : ℕ) (i : Fin 6) : ℕ := (([[1, 2, 2, 1, 2, 1], [2, 1, 2, 6, 2, 2], [2, 6, 8, 5, 8, 2]] : List (List ℕ)).getD k []).getD i.val 0

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs) : χ.order = 12 := by
  refine order_of_table cs χ (p := 0) (q := 0) (θ := 0) (by norm_num) (fun i k h h2 h3 => ((show ∀ i k : Fin 6, i = k ∨ CoxeterMatrix.E₆ i k = 2 ∨ CoxeterMatrix.E₆ i k = 3 from (by intro i; fin_cases i <;> decide)) i k).elim (fun h4 => absurd h4 h) (fun h4 => absurd h4 (not_or.2 ⟨h2, h3⟩))) 0 col rfl par dep (by decide) 12 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 := by
    have h1 : r ∈ Nat.primeFactors 12 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

theorem sg_step : ∀ k < 2, ∀ i : Fin 6, sg (k + 1) i = ∑ j, wa (CoxeterMatrix.E₆ i j) * sg k j := by decide
theorem sg_zero : ∀ i, sg 0 i = if col i then 1 else 2 := by decide

end TE6

namespace TE7

def col : Fin 7 → Bool := ![true, false, false, true, false, true, false]
def par : Fin 7 → Fin 7 := ![0, 3, 0, 2, 3, 4, 5]
def dep : Fin 7 → ℕ := ![0, 3, 1, 2, 3, 4, 5]
def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]]]
def tab (j : Fin 7) (k : ℕ) (i : Fin 7) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)
def sg (k : ℕ) (i : Fin 7) : ℕ := (([[1, 2, 2, 1, 2, 1, 2], [2, 1, 2, 6, 2, 4, 1], [2, 6, 8, 5, 10, 3, 4]] : List (List ℕ)).getD k []).getD i.val 0

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₇ W) (χ : Bicolouring cs) : χ.order = 18 := by
  refine order_of_table cs χ (p := 0) (q := 0) (θ := 0) (by norm_num) (fun i k h h2 h3 => ((show ∀ i k : Fin 7, i = k ∨ CoxeterMatrix.E₇ i k = 2 ∨ CoxeterMatrix.E₇ i k = 3 from (by intro i; fin_cases i <;> decide)) i k).elim (fun h4 => absurd h4 h) (fun h4 => absurd h4 (not_or.2 ⟨h2, h3⟩))) 0 col rfl par dep (by decide) 18 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 := by
    have h1 : r ∈ Nat.primeFactors 18 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 18 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

theorem sg_step : ∀ k < 2, ∀ i : Fin 7, sg (k + 1) i = ∑ j, wa (CoxeterMatrix.E₇ i j) * sg k j := by decide
theorem sg_zero : ∀ i, sg 0 i = if col i then 1 else 2 := by decide

end TE7

namespace TE8

def col : Fin 8 → Bool := ![true, false, false, true, false, true, false, true]
def par : Fin 8 → Fin 8 := ![0, 3, 0, 2, 3, 4, 5, 6]
def dep : Fin 8 → ℕ := ![0, 3, 1, 2, 3, 4, 5, 6]
def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-4, 0), (-3, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-5, 0), (-4, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-4, 0), (-6, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (4, 0), (3, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (4, 0), (3, 0), (2, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (5, 0), (4, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (4, 0), (6, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (3, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (4, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (3, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-3, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-4, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-3, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-5, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0)], [(-2, 0), (-2, 0), (-3, 0), (-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0)], [(-1, 0), (-2, 0), (-2, 0), (-4, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-3, 0), (-3, 0), (-2, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 0)], [(2, 0), (2, 0), (3, 0), (4, 0), (3, 0), (2, 0), (1, 0), (0, 0)], [(1, 0), (2, 0), (2, 0), (4, 0), (3, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (3, 0), (3, 0), (2, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (2, 0), (2, 0), (3, 0), (2, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (2, 0), (3, 0), (2, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (2, 0), (2, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-2, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-2, 0), (-3, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-2, 0), (-2, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (-2, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]]]
def tab (j : Fin 8) (k : ℕ) (i : Fin 8) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)
def sg (k : ℕ) (i : Fin 8) : ℕ := (([[1, 2, 2, 1, 2, 1, 2, 1], [2, 1, 2, 6, 2, 4, 2, 2], [2, 6, 8, 5, 10, 4, 6, 2], [8, 5, 7, 24, 9, 16, 6, 6], [7, 24, 32, 21, 40, 15, 22, 6]] : List (List ℕ)).getD k []).getD i.val 0

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) : χ.order = 30 := by
  refine order_of_table cs χ (p := 0) (q := 0) (θ := 0) (by norm_num) (fun i k h h2 h3 => ((show ∀ i k : Fin 8, i = k ∨ CoxeterMatrix.E₈ i k = 2 ∨ CoxeterMatrix.E₈ i k = 3 from (by intro i; fin_cases i <;> decide)) i k).elim (fun h4 => absurd h4 h) (fun h4 => absurd h4 (not_or.2 ⟨h2, h3⟩))) 0 col rfl par dep (by decide) 30 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 ∨ r = 5 := by
    have h1 : r ∈ Nat.primeFactors 30 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

theorem sg_step : ∀ k < 4, ∀ i : Fin 8, sg (k + 1) i = ∑ j, wa (CoxeterMatrix.E₈ i j) * sg k j := by decide
theorem sg_zero : ∀ i, sg 0 i = if col i then 1 else 2 := by decide

end TE8

namespace TF4

def col : Fin 4 → Bool := ![true, false, true, false]
def par : Fin 4 → Fin 4 := ![0, 0, 1, 2]
def dep : Fin 4 → ℕ := ![0, 1, 2, 3]
def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, -1), (0, -1)], [(-1, 0), (-2, 0), (0, -1), (0, 0)], [(-1, 0), (-1, 0), (0, -1), (0, -1)], [(0, 0), (-1, 0), (0, -1), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 1), (0, 1)], [(1, 0), (2, 0), (0, 1), (0, 0)], [(1, 0), (1, 0), (0, 1), (0, 1)], [(0, 0), (1, 0), (0, 1), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (2, 0), (0, 1), (0, 1)], [(1, 0), (3, 0), (0, 2), (0, 1)], [(2, 0), (3, 0), (0, 2), (0, 1)], [(1, 0), (2, 0), (0, 2), (0, 1)], [(1, 0), (1, 0), (0, 1), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-2, 0), (0, -1), (0, -1)], [(-1, 0), (-3, 0), (0, -2), (0, -1)], [(-2, 0), (-3, 0), (0, -2), (0, -1)], [(-1, 0), (-2, 0), (0, -2), (0, -1)], [(-1, 0), (-1, 0), (0, -1), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, -1), (-1, 0), (-1, 0)], [(0, -1), (0, -2), (-2, 0), (-1, 0)], [(0, -1), (0, -2), (-3, 0), (-2, 0)], [(0, -1), (0, -2), (-3, 0), (-1, 0)], [(0, -1), (0, -1), (-2, 0), (-1, 0)], [(0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (0, 1), (1, 0), (1, 0)], [(0, 1), (0, 2), (2, 0), (1, 0)], [(0, 1), (0, 2), (3, 0), (2, 0)], [(0, 1), (0, 2), (3, 0), (1, 0)], [(0, 1), (0, 1), (2, 0), (1, 0)], [(0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 1), (1, 0), (0, 0)], [(0, 1), (0, 1), (1, 0), (1, 0)], [(0, 0), (0, 1), (2, 0), (1, 0)], [(0, 1), (0, 1), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, -1), (-1, 0), (0, 0)], [(0, -1), (0, -1), (-1, 0), (-1, 0)], [(0, 0), (0, -1), (-2, 0), (-1, 0)], [(0, -1), (0, -1), (-1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (-1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0)]]]
def tab (j : Fin 4) (k : ℕ) (i : Fin 4) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)
def sg (k : ℕ) (i : Fin 4) : ℕ := (([[1, 2, 1, 2], [2, 4, 8, 1]] : List (List ℕ)).getD k []).getD i.val 0

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.F₄ W) (χ : Bicolouring cs) : χ.order = 12 := by
  refine order_of_table cs χ (p := 0) (q := 2) (θ := Real.sqrt 2) (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num) (fun i k h h2 h3 => by
    have h4 : CoxeterMatrix.F₄ i k = 4 := ((((show ∀ i k : Fin 4, i = k ∨ CoxeterMatrix.F₄ i k = 2 ∨ CoxeterMatrix.F₄ i k = 3 ∨ CoxeterMatrix.F₄ i k = 4 from (by intro i; fin_cases i <;> decide)) i k).resolve_left h).resolve_left h2).resolve_left h3
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h4, show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four]; ring) 0 col rfl par dep (by decide) 12 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 := by
    have h1 : r ∈ Nat.primeFactors 12 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 12 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

theorem sg_step : ∀ k < 1, ∀ i : Fin 4, sg (k + 1) i = ∑ j, wa (CoxeterMatrix.F₄ i j) * sg k j := by decide
theorem sg_zero : ∀ i, sg 0 i = if col i then 1 else 2 := by decide

end TF4

namespace TH3

def col : Fin 3 → Bool := ![true, false, true]
def par : Fin 3 → Fin 3 := ![0, 0, 1]
def dep : Fin 3 → ℕ := ![0, 1, 2]
def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (0, 0)], [(0, 0), (0, -1), (0, -1)], [(0, -1), (0, -1), (-1, 0)], [(0, 0), (-1, 0), (0, -1)], [(-1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (0, 0)], [(0, 0), (0, 1), (0, 1)], [(0, 1), (0, 1), (1, 0)], [(0, 0), (1, 0), (0, 1)], [(1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0)], [(1, 0), (1, 1), (0, 1)], [(0, 1), (0, 2), (1, 1)], [(0, 1), (1, 1), (1, 1)], [(1, 0), (1, 0), (0, 1)], [(0, 0), (-1, 0), (0, 0)], [(-1, 0), (-1, -1), (0, -1)], [(0, -1), (0, -2), (-1, -1)], [(0, -1), (-1, -1), (-1, -1)], [(-1, 0), (-1, 0), (0, -1)], [(0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0)], [(0, 0), (0, -1), (-1, 0)], [(0, -1), (-1, -1), (0, -1)], [(-1, 0), (-1, -1), (-1, -1)], [(0, -1), (0, -1), (0, -1)], [(0, 0), (0, 0), (-1, 0)], [(0, 0), (0, 1), (1, 0)], [(0, 1), (1, 1), (0, 1)], [(1, 0), (1, 1), (1, 1)], [(0, 1), (0, 1), (0, 1)], [(0, 0), (0, 0), (1, 0)]]]
def tab (j : Fin 3) (k : ℕ) (i : Fin 3) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)
def sg (k : ℕ) (i : Fin 3) : ℕ := (([[1, 2, 1], [2, 4, 6]] : List (List ℕ)).getD k []).getD i.val 0

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs) : χ.order = 10 := by
  refine order_of_table cs χ (p := 1) (q := 1) (θ := (1 + Real.sqrt 5) / 2) (by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num); push_cast; nlinarith) (fun i k h h2 h3 => by
    have h4 : CoxeterMatrix.H₃ i k = 5 := ((((show ∀ i k : Fin 3, i = k ∨ CoxeterMatrix.H₃ i k = 2 ∨ CoxeterMatrix.H₃ i k = 3 ∨ CoxeterMatrix.H₃ i k = 5 from (by intro i; fin_cases i <;> decide)) i k).resolve_left h).resolve_left h2).resolve_left h3
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h4, show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]; ring) 0 col rfl par dep (by decide) 10 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 5 := by
    have h1 : r ∈ Nat.primeFactors 10 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

theorem sg_step : ∀ k < 1, ∀ i : Fin 3, sg (k + 1) i = ∑ j, wa (CoxeterMatrix.H₃ i j) * sg k j := by decide
theorem sg_zero : ∀ i, sg 0 i = if col i then 1 else 2 := by decide

end TH3

namespace TH4

def col : Fin 4 → Bool := ![true, false, true, false]
def par : Fin 4 → Fin 4 := ![0, 0, 1, 2]
def dep : Fin 4 → ℕ := ![0, 1, 2, 3]
def tabL : List (List (List R)) := [[[(1, 0), (0, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0), (0, -1)], [(0, 0), (0, -1), (0, -1), (-1, 0)], [(0, -1), (0, -1), (0, -1), (0, -1)], [(0, 0), (-1, 0), (-1, -1), (-1, -1)], [(-1, 0), (-1, -1), (-1, -1), (0, -1)], [(0, -1), (0, -1), (-1, -1), (-1, -1)], [(0, 0), (0, -1), (0, -2), (-1, -1)], [(0, -1), (-1, -1), (-1, -1), (0, -1)], [(-1, 0), (-1, 0), (-1, -1), (-1, -1)], [(0, 0), (0, -1), (-1, -1), (0, -1)], [(0, -1), (0, -1), (0, -1), (-1, 0)], [(0, 0), (0, 0), (0, -1), (0, -1)], [(0, 0), (-1, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 1)], [(0, 0), (0, 1), (0, 1), (1, 0)], [(0, 1), (0, 1), (0, 1), (0, 1)], [(0, 0), (1, 0), (1, 1), (1, 1)], [(1, 0), (1, 1), (1, 1), (0, 1)], [(0, 1), (0, 1), (1, 1), (1, 1)], [(0, 0), (0, 1), (0, 2), (1, 1)], [(0, 1), (1, 1), (1, 1), (0, 1)], [(1, 0), (1, 0), (1, 1), (1, 1)], [(0, 0), (0, 1), (1, 1), (0, 1)], [(0, 1), (0, 1), (0, 1), (1, 0)], [(0, 0), (0, 0), (0, 1), (0, 1)], [(0, 0), (1, 0), (1, 0), (0, 0)], [(1, 0), (0, 0), (0, 0), (0, 0)]],
  [[(0, 0), (1, 0), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0), (0, 1)], [(0, 0), (0, 1), (1, 1), (1, 1)], [(0, 1), (0, 2), (0, 2), (1, 1)], [(0, 1), (1, 1), (1, 2), (1, 2)], [(1, 0), (2, 1), (2, 2), (1, 2)], [(1, 1), (1, 2), (2, 2), (1, 2)], [(0, 1), (0, 2), (1, 3), (2, 2)], [(0, 1), (1, 2), (1, 3), (1, 2)], [(1, 1), (2, 1), (2, 2), (1, 2)], [(1, 0), (1, 1), (2, 2), (1, 2)], [(0, 1), (0, 2), (1, 2), (1, 1)], [(0, 1), (0, 1), (0, 2), (1, 1)], [(0, 0), (1, 0), (1, 1), (0, 1)], [(1, 0), (1, 0), (1, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0)], [(-1, 0), (-1, 0), (-1, 0), (0, -1)], [(0, 0), (0, -1), (-1, -1), (-1, -1)], [(0, -1), (0, -2), (0, -2), (-1, -1)], [(0, -1), (-1, -1), (-1, -2), (-1, -2)], [(-1, 0), (-2, -1), (-2, -2), (-1, -2)], [(-1, -1), (-1, -2), (-2, -2), (-1, -2)], [(0, -1), (0, -2), (-1, -3), (-2, -2)], [(0, -1), (-1, -2), (-1, -3), (-1, -2)], [(-1, -1), (-2, -1), (-2, -2), (-1, -2)], [(-1, 0), (-1, -1), (-2, -2), (-1, -2)], [(0, -1), (0, -2), (-1, -2), (-1, -1)], [(0, -1), (0, -1), (0, -2), (-1, -1)], [(0, 0), (-1, 0), (-1, -1), (0, -1)], [(-1, 0), (-1, 0), (-1, 0), (0, 0)], [(0, 0), (1, 0), (0, 0), (0, 0)]],
  [[(0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (-1, 0), (-1, 0), (0, -1)], [(-1, 0), (-1, -1), (-1, -1), (-1, -1)], [(0, -1), (0, -2), (-1, -2), (-1, -2)], [(0, -1), (-1, -2), (-1, -3), (-2, -2)], [(-1, -1), (-2, -2), (-2, -3), (-1, -3)], [(-1, -1), (-2, -2), (-3, -3), (-2, -3)], [(-1, -1), (-1, -3), (-2, -4), (-2, -3)], [(0, -2), (-1, -3), (-2, -4), (-2, -3)], [(-1, -1), (-2, -2), (-2, -4), (-2, -3)], [(-1, -1), (-2, -2), (-3, -3), (-1, -3)], [(-1, -1), (-1, -2), (-2, -3), (-2, -2)], [(0, -1), (0, -2), (-1, -3), (-1, -2)], [(0, -1), (-1, -1), (-1, -2), (-1, -1)], [(-1, 0), (-1, 0), (-1, -1), (0, -1)], [(0, 0), (0, 0), (-1, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (0, 1)], [(1, 0), (1, 1), (1, 1), (1, 1)], [(0, 1), (0, 2), (1, 2), (1, 2)], [(0, 1), (1, 2), (1, 3), (2, 2)], [(1, 1), (2, 2), (2, 3), (1, 3)], [(1, 1), (2, 2), (3, 3), (2, 3)], [(1, 1), (1, 3), (2, 4), (2, 3)], [(0, 2), (1, 3), (2, 4), (2, 3)], [(1, 1), (2, 2), (2, 4), (2, 3)], [(1, 1), (2, 2), (3, 3), (1, 3)], [(1, 1), (1, 2), (2, 3), (2, 2)], [(0, 1), (0, 2), (1, 3), (1, 2)], [(0, 1), (1, 1), (1, 2), (1, 1)], [(1, 0), (1, 0), (1, 1), (0, 1)], [(0, 0), (0, 0), (1, 0), (0, 0)]],
  [[(0, 0), (0, 0), (0, 0), (1, 0)], [(0, 0), (0, 1), (0, 1), (0, 1)], [(0, 1), (1, 1), (1, 1), (1, 1)], [(1, 0), (1, 1), (1, 2), (1, 2)], [(0, 1), (1, 2), (2, 2), (1, 2)], [(1, 1), (1, 2), (1, 3), (2, 2)], [(0, 1), (1, 2), (2, 3), (1, 3)], [(1, 1), (2, 2), (2, 3), (2, 2)], [(1, 1), (1, 2), (2, 3), (1, 3)], [(0, 1), (1, 2), (2, 3), (2, 2)], [(1, 1), (1, 2), (1, 3), (1, 2)], [(0, 1), (1, 1), (2, 2), (1, 2)], [(1, 0), (1, 1), (1, 2), (1, 1)], [(0, 1), (0, 1), (1, 1), (0, 1)], [(0, 0), (0, 0), (0, 1), (1, 0)], [(0, 0), (0, 0), (0, 0), (-1, 0)], [(0, 0), (0, -1), (0, -1), (0, -1)], [(0, -1), (-1, -1), (-1, -1), (-1, -1)], [(-1, 0), (-1, -1), (-1, -2), (-1, -2)], [(0, -1), (-1, -2), (-2, -2), (-1, -2)], [(-1, -1), (-1, -2), (-1, -3), (-2, -2)], [(0, -1), (-1, -2), (-2, -3), (-1, -3)], [(-1, -1), (-2, -2), (-2, -3), (-2, -2)], [(-1, -1), (-1, -2), (-2, -3), (-1, -3)], [(0, -1), (-1, -2), (-2, -3), (-2, -2)], [(-1, -1), (-1, -2), (-1, -3), (-1, -2)], [(0, -1), (-1, -1), (-2, -2), (-1, -2)], [(-1, 0), (-1, -1), (-1, -2), (-1, -1)], [(0, -1), (0, -1), (-1, -1), (0, -1)], [(0, 0), (0, 0), (0, -1), (-1, 0)], [(0, 0), (0, 0), (0, 0), (1, 0)]]]
def tab (j : Fin 4) (k : ℕ) (i : Fin 4) : R := ((tabL.getD j.val []).getD k []).getD i.val (0, 0)
def sg (k : ℕ) (i : Fin 4) : ℕ := (([[1, 2, 1, 2], [2, 2, 8, 3], [2, 10, 11, 24]] : List (List ℕ)).getD k []).getD i.val 0

theorem order {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₄ W) (χ : Bicolouring cs) : χ.order = 30 := by
  refine order_of_table cs χ (p := 1) (q := 1) (θ := (1 + Real.sqrt 5) / 2) (by have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num); push_cast; nlinarith) (fun i k h h2 h3 => by
    have h4 : CoxeterMatrix.H₄ i k = 5 := ((((show ∀ i k : Fin 4, i = k ∨ CoxeterMatrix.H₄ i k = 2 ∨ CoxeterMatrix.H₄ i k = 3 ∨ CoxeterMatrix.H₄ i k = 5 from (by intro i; fin_cases i <;> decide)) i k).resolve_left h).resolve_left h2).resolve_left h3
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h4, show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]; ring) 0 col rfl par dep (by decide) 30 (by norm_num) tab (by decide) (by decide) (by decide) fun r hr hrN => ?_
  have h : r = 2 ∨ r = 3 ∨ r = 5 := by
    have h1 : r ∈ Nat.primeFactors 30 := Nat.mem_primeFactors.2 ⟨hr, hrN, by norm_num⟩
    have h2 : Nat.primeFactors 30 = {2, 3, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩

theorem sg_step : ∀ k < 2, ∀ i : Fin 4, sg (k + 1) i = ∑ j, wa (CoxeterMatrix.H₄ i j) * sg k j := by decide
theorem sg_zero : ∀ i, sg 0 i = if col i then 1 else 2 := by decide

end TH4

end L85Row

/-! ### The exceptional types: the rows -/

namespace L85Row

open F16 F18 HXL85CYC Num

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- a diagram automorphism that keeps the colours keeps the walk counts -/
theorem walk_inv {n : ℕ} {M : CoxeterMatrix (Fin n)} (p : Equiv.Perm (Fin n)) (hM : ∀ i j, M (p i) (p j) = M i j) (s : ℕ → Fin n → ℕ) (K : ℕ) (h0 : ∀ i, s 0 (p i) = s 0 i)
    (hs : ∀ k < K, ∀ i, s (k + 1) i = ∑ j, wa (M i j) * s k j) : ∀ k ≤ K, ∀ i, s k (p i) = s k i := by
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk i
    rw [hs k (by omega), hs k (by omega), ← Equiv.sum_comp p]
    exact Finset.sum_congr rfl fun j _ => by rw [hM, ih (by omega)]

/-- the opposition keeps the colours of the table -/
theorem opp_col {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hirr : IsIrreducible M) (heven : Even χ.order)
    (o : Fin n) (col : Fin n → Bool) (hcol : ∀ i, χ.colour i = !xor (χ.colour o) (col i)) :
    ∃ p : Equiv.Perm (Fin n), p = HXRF.U01Aux.oppPerm ⟨Fin n, M, W, cs, χ, hirr⟩ ∧ (∀ i j, M (p i) (p j) = M i j) ∧ (∀ i, col (p i) = col i) := by
  obtain ⟨⟨h1, h2⟩, _⟩ := HXRF.U01Aux.isColDiag_oppPerm ⟨Fin n, M, W, cs, χ, hirr⟩ heven
  refine ⟨_, rfl, h1, fun i => ?_⟩
  have h3 := h2 i
  change χ.colour _ = χ.colour i at h3
  rw [hcol, hcol i] at h3
  revert h3
  cases χ.colour o <;> cases col i <;> cases col ((HXRF.U01Aux.oppPerm ⟨Fin n, M, W, cs, χ, hirr⟩) i) <;> simp

/-- the opposition is trivial when the walk counts separate the nodes -/
theorem opp_one {n : ℕ} {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (hirr : IsIrreducible M) (heven : Even χ.order)
    (o : Fin n) (col : Fin n → Bool) (hcol : ∀ i, χ.colour i = !xor (χ.colour o) (col i)) (s : ℕ → Fin n → ℕ) (K : ℕ) (h0 : ∀ i, s 0 i = if col i then 1 else 2)
    (hs : ∀ k < K, ∀ i, s (k + 1) i = ∑ j, wa (M i j) * s k j) (hsep : ∀ i j, s K i = s K j → i = j) : HXRF.U01Aux.oppPerm ⟨Fin n, M, W, cs, χ, hirr⟩ = 1 := by
  obtain ⟨p, rfl, h1, h2⟩ := opp_col χ hirr heven o col hcol
  exact Equiv.ext fun i => hsep _ _ (walk_inv _ h1 s K (fun i => by rw [h0, h0, h2]) hs K le_rfl i)

section Rows
variable {W : Type} [Group W] [Finite W]

theorem TE7.irr : IsIrreducible CoxeterMatrix.E₇ := order_of_table.irr_of (col := TE7.col) 0 TE7.par TE7.dep (by decide)
theorem TE8.irr : IsIrreducible CoxeterMatrix.E₈ := order_of_table.irr_of (col := TE8.col) 0 TE8.par TE8.dep (by decide)
theorem TF4.irr : IsIrreducible CoxeterMatrix.F₄ := order_of_table.irr_of (col := TF4.col) 0 TF4.par TF4.dep (by decide)
theorem TH3.irr : IsIrreducible CoxeterMatrix.H₃ := order_of_table.irr_of (col := TH3.col) 0 TH3.par TH3.dep (by decide)
theorem TH4.irr : IsIrreducible CoxeterMatrix.H₄ := order_of_table.irr_of (col := TH4.col) 0 TH4.par TH4.dep (by decide)
theorem TE6.irr : IsIrreducible CoxeterMatrix.E₆ := order_of_table.irr_of (col := TE6.col) 0 TE6.par TE6.dep (by decide)

/-- **`H₃`: all rotation rows** -/
theorem rowsH3 {cs : CoxeterSystem CoxeterMatrix.H₃ W} (χ : Bicolouring cs) (j : ℕ) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  have ho := TH3.order cs χ
  let Q : CoxFactor := ⟨Fin 3, CoxeterMatrix.H₃, W, cs, χ, TH3.irr⟩
  by_cases hj : 12 ∣ 2 * j
  · exact half_all Q (fun he => .inl (opp_one χ TH3.irr he 0 TH3.col (colours χ 0 TH3.col rfl TH3.par TH3.dep (by decide)) TH3.sg 1 TH3.sg_zero TH3.sg_step (by decide))) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
  · refine row_long Q j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 3 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl : r = 1 := by omega
    omega

/-- **`F₄`: all rotation rows** -/
theorem rowsF4 {cs : CoxeterSystem CoxeterMatrix.F₄ W} (χ : Bicolouring cs) (j : ℕ) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  have ho := TF4.order cs χ
  let Q : CoxFactor := ⟨Fin 4, CoxeterMatrix.F₄, W, cs, χ, TF4.irr⟩
  by_cases hj : 14 ∣ 2 * j
  · exact half_all Q (fun he => .inl (opp_one χ TF4.irr he 0 TF4.col (colours χ 0 TF4.col rfl TF4.par TF4.dep (by decide)) TF4.sg 1 TF4.sg_zero TF4.sg_step (by decide))) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
  · refine row_long Q j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 4 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    all_goals omega

/-- **`H₄`: all rotation rows but those with `j ≡ 8` modulo 16** -/
theorem rowsH4 {cs : CoxeterSystem CoxeterMatrix.H₄ W} (χ : Bicolouring cs) (j : ℕ) (hj8 : j % 16 ≠ 8) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  have ho := TH4.order cs χ
  let Q : CoxFactor := ⟨Fin 4, CoxeterMatrix.H₄, W, cs, χ, TH4.irr⟩
  by_cases hj : 32 ∣ 2 * j
  · exact half_all Q (fun he => .inl (opp_one χ TH4.irr he 0 TH4.col (colours χ 0 TH4.col rfl TH4.par TH4.dep (by decide)) TH4.sg 2 TH4.sg_zero TH4.sg_step (by decide))) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
  · refine row_long Q j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 4 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    all_goals omega

/-- **`E₇`: all rotation rows but those with `j ≡ 5` modulo 10** -/
theorem rowsE7 {cs : CoxeterSystem CoxeterMatrix.E₇ W} (χ : Bicolouring cs) (j : ℕ) (hj5 : j % 10 ≠ 5) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  have ho := TE7.order cs χ
  let Q : CoxFactor := ⟨Fin 7, CoxeterMatrix.E₇, W, cs, χ, TE7.irr⟩
  by_cases hj : 20 ∣ 2 * j
  · exact half_all Q (fun he => .inl (opp_one χ TE7.irr he 0 TE7.col (colours χ 0 TE7.col rfl TE7.par TE7.dep (by decide)) TE7.sg 2 TE7.sg_zero TE7.sg_step (by decide))) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
  · refine row_long Q j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 7 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    all_goals omega

/-- **`E₈`: all rotation rows but those with `j ≡ 4, 8, 12` modulo 16** -/
theorem rowsE8 {cs : CoxeterSystem CoxeterMatrix.E₈ W} (χ : Bicolouring cs) (j : ℕ) (hj4 : j % 16 = 0 ∨ j % 4 ≠ 0) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  have ho := TE8.order cs χ
  let Q : CoxFactor := ⟨Fin 8, CoxeterMatrix.E₈, W, cs, χ, TE8.irr⟩
  by_cases hj : 32 ∣ 2 * j
  · exact half_all Q (fun he => .inl (opp_one χ TE8.irr he 0 TE8.col (colours χ 0 TE8.col rfl TE8.par TE8.dep (by decide)) TE8.sg 4 TE8.sg_zero TE8.sg_step (by decide))) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
  · refine row_long Q j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 8 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    all_goals omega

end Rows
end L85Row

/-! ### The dihedral type, and `E₆` by its fold to `F₄` -/

namespace L85Row

open F16 F18 HXL85CYC Num
open Fold0 (rp_mul rp_inv rp_inv' rp_one)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Dihedral
variable {W : Type} [Group W] [Finite W] {m : ℕ}

theorem irr_I (hm : 1 ≤ m) : IsIrreducible (CoxeterMatrix.I m) := by
  have h : (coxeterGraph (CoxeterMatrix.I m)).Adj 0 1 := (SimpleGraph.fromRel_adj _ _ _).2 ⟨by decide, .inl (by change m + 2 ≠ 2; omega)⟩
  refine ⟨⟨0⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun i => ?_⟩⟩
  fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact h.reachable

/-- **`I₂(m + 2)`, `m ≥ 1`: all rotation rows** -/
theorem rowsI2 (hm : 1 ≤ m) {cs : CoxeterSystem (CoxeterMatrix.I m) W} (χ : Bicolouring cs) (j : ℕ) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  let Q : CoxFactor := ⟨Fin 2, CoxeterMatrix.I m, W, cs, χ, irr_I hm⟩
  have hne : χ.colour 0 ≠ χ.colour 1 := by
    intro h
    have h7 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (show (0 : Fin 2) ≠ 1 by decide) h
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_eq_zero] at h7
    have h9 : ((CoxeterMatrix.I m 0 1 : ℕ) : ℝ) = m + 2 := by change ((m + 2 : ℕ) : ℝ) = _; push_cast; ring
    rw [h9] at h7
    have h10 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 0 < Real.cos (Real.pi / (m + 2)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 < Real.pi / ((m : ℝ) + 2) := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
    exact this.ne' h7
  -- the class products are the simple reflections
  have hs : ∀ (b : Bool) (i : Fin 2), χ.colour i = b → χ.prod b = cs.simple i := by
    intro b i hi
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext; intro v
    rw [F44.Bridge.prod_apply, F16.Glue.geometricRepresentation_simple_apply]
    have : Finset.univ.filter (fun k => χ.colour k = b) = {i} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; by_contra hk
        have h1 := h.trans hi.symm
        fin_cases i <;> fin_cases k <;> simp_all
      · rintro rfl; exact hi
    rw [this, Finset.sum_singleton]
  have ho : χ.order = m + 2 := by
    unfold Bicolouring.order
    cases h0 : χ.colour 0
    · have h1 : χ.colour 1 = true := by cases h : χ.colour 1 <;> simp_all
      rw [hs true 1 h1, hs false 0 h0]
      exact F16.Glue.orderOf_simple_mul_simple cs 1 0
    · have h1 : χ.colour 1 = false := by cases h : χ.colour 1 <;> simp_all
      rw [hs true 0 h0, hs false 1 h1]
      exact F16.Glue.orderOf_simple_mul_simple cs 0 1
  by_cases hj : m + 2 + 2 ∣ 2 * j
  · refine half_all Q (fun he => .inl ?_) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
    obtain ⟨⟨_, h2⟩, _⟩ := HXRF.U01Aux.isColDiag_oppPerm Q he
    refine Equiv.ext fun i => ?_
    by_contra hi
    have h3 : χ.colour (HXRF.U01Aux.oppPerm Q i) = χ.colour i := h2 i
    change HXRF.U01Aux.oppPerm Q i ≠ i at hi
    generalize (HXRF.U01Aux.oppPerm Q i : Fin 2) = k at h3 hi
    revert h3 hi
    change ∀ (_ : χ.colour k = χ.colour i), k ≠ i → False
    intro h3 hi
    fin_cases i <;> fin_cases k <;> simp_all
  · refine row_long Q j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 2 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl : r = 1 := by omega
    rw [mul_one] at h3; exact hj h3
end Dihedral

/-! #### a system below a finite one is finite -/

theorem finite_below {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (Q : CoxFactor) (P : (Q.B →₀ ℝ) →ₗ[ℝ] (B' →₀ ℝ)) (hP : Function.Surjective P)
    (h : ∀ k, ∃ u : Q.G, ∀ v, P (rp Q u v) = F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k) (P v)) : Finite W' := by
  have ex : ∀ w : W', ∃ u : Q.G, ∀ v, P (rp Q u v) = F16.CoxeterSystem.geometricRepresentation cs' w (P v) := by
    intro w
    refine cs'.simple_induction (p := fun w => ∃ u : Q.G, ∀ v, P (rp Q u v) = F16.CoxeterSystem.geometricRepresentation cs' w (P v)) w h ⟨1, fun v => by rw [rp_one, map_one]; rfl⟩ (fun w w' h h' => ?_)
    obtain ⟨u, hu⟩ := h; obtain ⟨u', hu'⟩ := h'
    exact ⟨u * u', fun v => by rw [rp_mul, hu, hu', map_mul]; rfl⟩
  choose f hf using ex
  refine Finite.of_injective f fun w w' he => ?_
  apply F16.Glue.geometricRepresentation_injective cs'
  apply LinearMap.ext; intro v
  obtain ⟨v, rfl⟩ := hP v
  rw [← hf, ← hf, he]

namespace TE6

/-- the flip of `E₆` -/
def fl : Equiv.Perm (Fin 6) := ⟨![5, 1, 4, 3, 2, 0], ![5, 1, 4, 3, 2, 0], by decide, by decide⟩
/-- the node of `F₄` under a node of `E₆` -/
def pi (i : Fin 6) : Fin 4 := ![3, 0, 2, 1, 2, 3] i
/-- a node of `E₆` over a node of `F₄` -/
def sec (k : Fin 4) : Fin 6 := ![1, 3, 4, 5] k
noncomputable def scl (i : Fin 6) : ℝ := if i = 1 ∨ i = 3 then 1 else Real.sqrt 2 / 2

theorem form6 (i j : Fin 6) : F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) = if CoxeterMatrix.E₆ i j = 1 then 1 else if CoxeterMatrix.E₆ i j = 3 then -(1 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h : CoxeterMatrix.E₆ i j = 1 ∨ CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by revert j; revert i; intro i; fin_cases i <;> decide
  rcases h with h | h | h <;> rw [h]
  · simp
  · simp
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num

theorem form4 (i j : Fin 4) : F16.CoxeterMatrix.geometricForm CoxeterMatrix.F₄ (simpleRoot i) (simpleRoot j) =
    if CoxeterMatrix.F₄ i j = 1 then 1 else if CoxeterMatrix.F₄ i j = 3 then -(1 / 2) else if CoxeterMatrix.F₄ i j = 4 then -(Real.sqrt 2 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h : CoxeterMatrix.F₄ i j = 1 ∨ CoxeterMatrix.F₄ i j = 2 ∨ CoxeterMatrix.F₄ i j = 3 ∨ CoxeterMatrix.F₄ i j = 4 := by revert j; revert i; intro i; fin_cases i <;> decide
  rcases h with h | h | h | h <;> rw [h]
  · simp
  · simp
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]; norm_num
  · rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four]; norm_num

theorem gram6 (k : Fin 4) (j : Fin 6) : scl j * F16.CoxeterMatrix.geometricForm CoxeterMatrix.F₄ (simpleRoot k) (simpleRoot (pi j)) =
    ∑ i ∈ Finset.univ.filter (fun i => pi i = k), scl i * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot j) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Finset.sum_filter, form4]
  simp only [form6, Fin.sum_univ_six]
  fin_cases k <;> fin_cases j <;> simp [pi, scl, CoxeterMatrix.E₆, CoxeterMatrix.F₄] <;> nlinarith

theorem fib6 : ∀ i j : Fin 6, pi j = pi i ↔ (j = i ∨ j = fl i) := by intro i; fin_cases i <;> decide
theorem orth6 : ∀ i : Fin 6, fl i ≠ i → CoxeterMatrix.E₆ i (fl i) = 2 := by decide
theorem mat6 : ∀ i j : Fin 6, CoxeterMatrix.E₆ (fl i) (fl j) = CoxeterMatrix.E₆ i j := by intro i; fin_cases i <;> decide

end TE6
end L85Row

/-! ### `E₆`: all rotation rows -/

namespace L85Row

open F16 F18 HXL85CYC Num
open Fold0 (rp_mul rp_inv rp_inv' rp_one lin_ext)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TE6
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W) (χ : Bicolouring cs)

@[reducible] def Q6 : CoxFactor := ⟨Fin 6, CoxeterMatrix.E₆, W, cs, χ, TE6.irr⟩

/-- the system of type `F₄` -/
abbrev W4 : Type := (CoxeterMatrix.F₄).Group
/-- its Coxeter system -/
def cs4 : CoxeterSystem CoxeterMatrix.F₄ W4 := (CoxeterMatrix.F₄).toCoxeterSystem

/-- the projection -/
noncomputable def P6 : (Fin 6 →₀ ℝ) →ₗ[ℝ] (Fin 4 →₀ ℝ) := Finsupp.linearCombination ℝ fun i => scl i • simpleRoot (pi i)
theorem P6_simple (i : Fin 6) : P6 (simpleRoot i) = scl i • simpleRoot (pi i) := by simp [P6, simpleRoot]
theorem scl_pos (i : Fin 6) : 0 < scl i := by unfold scl; split_ifs <;> positivity
theorem scl_fl (i : Fin 6) : scl (fl i) = scl i := by
  unfold scl
  have : (fl i = 1 ∨ fl i = 3) ↔ (i = 1 ∨ i = 3) := by revert i; decide
  simp only [this]
theorem pi_sec (k : Fin 4) : pi (sec k) = k := by revert k; decide

theorem P6_surj : Function.Surjective P6 := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg => obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, map_add _ _ _⟩
  | single k r =>
    refine ⟨(r / scl (sec k)) • simpleRoot (sec k), ?_⟩
    rw [map_smul, P6_simple, smul_smul, div_mul_cancel₀ _ (scl_pos _).ne', pi_sec]; simp [simpleRoot]

theorem form_P6 (k : Fin 4) (v : Fin 6 →₀ ℝ) : F16.CoxeterMatrix.geometricForm CoxeterMatrix.F₄ (simpleRoot k) (P6 v) =
    ∑ i ∈ Finset.univ.filter (fun i => pi i = k), scl i * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
  | single j r =>
    have H : Finsupp.single j r = r • simpleRoot j := by simp [simpleRoot]
    rw [H, map_smul, map_smul, P6_simple, map_smul, smul_eq_mul, smul_eq_mul, gram6, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

theorem lift6 (k : Fin 4) : ∃ u : W, ∀ v, P6 (F16.CoxeterSystem.geometricRepresentation cs u v) = F16.CoxeterSystem.geometricRepresentation cs4 (cs4.simple k) (P6 v) := by
  obtain ⟨i, rfl⟩ : ∃ i, pi i = k := ⟨sec k, pi_sec k⟩
  have rs : ∀ (i : Fin 6) v, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v = v - (2 * F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) v) • simpleRoot i := fun i v => F16.Glue.geometricRepresentation_simple_apply cs i v
  by_cases h : fl i = i
  · refine ⟨cs.simple i, fun v => ?_⟩
    have hf : Finset.univ.filter (fun j => pi j = pi i) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; rw [fib6, h, or_self]
    rw [rs, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, P6_simple, form_P6, hf, Finset.sum_singleton, smul_smul]; congr 2; ring
  · have ho : F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i) (simpleRoot (fl i)) = 0 := by
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, orth6 i h]; simp
    refine ⟨cs.simple i * cs.simple (fl i), fun v => ?_⟩
    have hf : Finset.univ.filter (fun j => pi j = pi i) = {i, fl i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]; rw [fib6]
    have hp : pi (fl i) = pi i := (fib6 i (fl i)).2 (.inr rfl)
    rw [map_mul, Module.End.mul_apply, rs, rs, map_sub (F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i)), map_smul (F16.CoxeterMatrix.geometricForm CoxeterMatrix.E₆ (simpleRoot i)), ho, smul_zero, sub_zero,
      F16.Glue.geometricRepresentation_simple_apply, map_sub, map_sub, map_smul, map_smul, P6_simple, P6_simple, form_P6, hf, Finset.sum_pair (Ne.symm h), hp, scl_fl, smul_smul, smul_smul, sub_sub, ← add_smul]
    congr 2; ring

include cs χ in
theorem finite4 : Finite W4 := finite_below cs4 (Q6 cs χ) P6 P6_surj (fun k => lift6 cs k)

theorem sec_mat : ∀ i j : Fin 4, i = j ∨ CoxeterMatrix.F₄ i j = 2 ∨ CoxeterMatrix.E₆ (sec i) (sec j) ≠ 2 := by intro i; fin_cases i <;> decide
theorem ent6 : ∀ i j : Fin 6, i = j ∨ CoxeterMatrix.E₆ i j = 2 ∨ CoxeterMatrix.E₆ i j = 3 := by intro i; fin_cases i <;> decide

/-- the colours of `F₄` -/
def chi4 : Bicolouring cs4 where
  colour k := χ.colour (sec k)
  comm i j h := by
    by_cases hij : i = j
    · rw [hij]
    · have hM : CoxeterMatrix.F₄ i j = 2 := by
        by_contra hc
        have h1 : CoxeterMatrix.E₆ (sec i) (sec j) ≠ 2 := ((sec_mat i j).resolve_left hij).resolve_left hc
        have h2 : sec i ≠ sec j := fun h => hij (by rw [← pi_sec i, h, pi_sec])
        have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h2 h
        rw [form6, ite_eq_right (CoxeterMatrix.E₆.off_diagonal _ _ h2)] at h0
        have h3 : CoxeterMatrix.E₆ (sec i) (sec j) = 3 := ((ent6 _ _).resolve_left h2).resolve_left h1
        rw [ite_eq_left h3] at h0; norm_num at h0
      exact F18.OptApi.simple_commute_of_two cs4 hM

@[reducible] noncomputable def Q4 : CoxFactor := @CoxFactor.mk (Fin 4) inferInstance inferInstance CoxeterMatrix.F₄ W4 inferInstance (finite4 cs χ) cs4 (chi4 cs χ) TF4.irr

theorem col6 (i : Fin 6) : χ.colour (sec (pi i)) = χ.colour i := by
  have h := colours χ 0 TE6.col rfl TE6.par TE6.dep (by decide)
  rw [h, h i]
  have : TE6.col (sec (pi i)) = TE6.col i := by revert i; decide
  rw [this]

/-- **`E₆` folds to `F₄`** -/
noncomputable def fold6 : Fold0 (Q6 cs χ) (Q4 cs χ) where
  δ := fl
  π := pi
  sc := scl
  col := ⟨fun i j => mat6 i j, fun i => by
    have h1 := col6 cs χ (fl i); have h2 := col6 cs χ i
    have h3 : pi (fl i) = pi i := (fib6 i (fl i)).2 (.inr rfl)
    rw [h3] at h1; exact h1.symm.trans h2⟩
  inv := fun i => (fl).left_inv i
  orth := fun i h => orth6 i h
  fib := fun i j => fib6 i j
  surj := fun k => ⟨sec k, pi_sec k⟩
  colr := fun i => col6 cs χ i
  scpos := scl_pos
  scd := fun i => scl_fl i
  gram := fun k j => by convert gram6 k j

/-- a diagram automorphism of `E₆` is the identity or the flip -/
theorem aut6 (p : Equiv.Perm (Fin 6)) (hM : ∀ i j, CoxeterMatrix.E₆ (p i) (p j) = CoxeterMatrix.E₆ i j) (hw : ∀ i, p i = i ∨ p i = fl i) : p = 1 ∨ p = fl := by
  have h0 := hw 0; have h2 := hw 2; have h4 := hw 4; have h5 := hw 5; have h1 := hw 1; have h3 := hw 3
  have m02 := hM 0 2; have m24 := hM 2 4; have m45 := hM 4 5; have m04 := hM 0 4; have m25 := hM 2 5; have m05 := hM 0 5
  have e1 : p 1 = 1 := by rcases h1 with h | h; exacts [h, h]
  have e3 : p 3 = 3 := by rcases h3 with h | h; exacts [h, h]
  rcases h0 with h0 | h0
  · left
    have e2 : p 2 = 2 := by
      rcases h2 with h | h
      · exact h
      · rw [h0, h] at m02; exact absurd m02 (by decide)
    have e4 : p 4 = 4 := by
      rcases h4 with h | h
      · exact h
      · rw [e2, h] at m24; exact absurd m24 (by decide)
    have e5 : p 5 = 5 := by
      rcases h5 with h | h
      · exact h
      · rw [h0, h] at m05; exact absurd m05 (by decide)
    ext i; fin_cases i <;> simp [h0, e1, e2, e3, e4, e5]
  · right
    have h0' : p 0 = 5 := h0
    have e2 : p 2 = 4 := by
      rcases h2 with h | h
      · rw [h0', h] at m02; exact absurd m02 (by decide)
      · exact h
    have e4 : p 4 = 2 := by
      rcases h4 with h | h
      · rw [e2, h] at m24; exact absurd m24 (by decide)
      · exact h
    have e5 : p 5 = 0 := by
      rcases h5 with h | h
      · rw [h0', h] at m05; exact absurd m05 (by decide)
      · exact h
    ext i; fin_cases i <;> simp [h0', e1, e2, e3, e4, e5, fl]

end TE6

open TE6 in
/-- **`E₆`: all rotation rows** (`E₆` at 7 included) -/
theorem rowsE6 {W : Type} [Group W] [Finite W] {cs : CoxeterSystem CoxeterMatrix.E₆ W} (χ : Bicolouring cs) (j : ℕ) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  have ho := TE6.order cs χ
  by_cases hj : 14 ∣ 2 * j
  · refine half_all (Q6 cs χ) (fun he => ?_) j (by change χ.order + 2 ∣ _; rw [ho]; exact hj) u
    obtain ⟨p, hp, h1, h2⟩ := opp_col χ TE6.irr he 0 TE6.col (colours χ 0 TE6.col rfl TE6.par TE6.dep (by decide))
    have hw := walk_inv p h1 TE6.sg 2 (fun i => by rw [TE6.sg_zero, TE6.sg_zero, h2]) TE6.sg_step 2 le_rfl
    have hs : ∀ i j, TE6.sg 2 i = TE6.sg 2 j → i = j ∨ i = fl j := by intro i; fin_cases i <;> decide
    rcases aut6 p h1 (fun i => hs _ _ (hw i)) with h | h
    · left; exact hp.symm.trans h
    · right; exact ⟨Q4 cs χ, (fold6 cs χ).up, h.symm.trans hp⟩
  · refine row_long (Q6 cs χ) j (fun r h1 h2 h3 => ?_) u
    change 2 * r ≤ 6 at h2; change χ.order + 2 ∣ _ at h3; rw [ho] at h3
    obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    all_goals omega

end L85Row

/-! ### Type D: the polygon model, chords only -/

namespace L85Row.TD

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM4AAux DNM1Aux DNM4BAux
open HXL85DN (Sd Ev Lt Mv lact nu sgl mem_Lt len_of start_not lab_neg lab_ext lab_inj' start_mod nat_mod_eq side_eq start_ex start_ex' chord_start no_cross far_of arc_sub arc_disj mem_arc_iff cnt_Lt sub_lsub Lt_act Lt_neg nu_sq nu_comm
  sd_one sd_nest sd_disj sd_cross sd_diam sd_anti sd_congr sd_move ev_face elem_of pair_good lt_sub TM mv_TM)

variable {n : ℕ}

/-- the chord has the side `[x, x + L]` of the `2n`-gon, with the `L - 1` signed coordinates `S` -/
def Sh (n : ℕ) (p : Vec n × Vec n) (x : ℤ) (L : ℕ) (S : Finset (Letter n)) : Prop :=
  ∃ E ∈ polyElems n, ∃ (s : Bool) (y : Vec n), p = (Theta n E, y) ∧ isChord E = true ∧ Ev E y ∧ plen n E = L ∧ sideStart n E s ≡ x [ZMOD 2 * (n : ℤ)] ∧
    (∀ i, sideLab E y s i = 0 ∨ sideLab E y s i = 1 ∨ sideLab E y s i = -1) ∧ Lt (sideLab E y s) = S ∧ S.card + 1 = L

theorem Sh.per {p : Vec n × Vec n} {x x' : ℤ} {L : ℕ} {S : Finset (Letter n)} (h : Sh n p x L S) (hx : x' ≡ x [ZMOD 2 * (n : ℤ)]) : Sh n p x' L S := by
  obtain ⟨E, hE, s, y, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨E, hE, s, y, h1, h2, h3, h4, h5.trans hx.symm, h6⟩

theorem Sh.len {p : Vec n × Vec n} {x : ℤ} {L : ℕ} {S : Finset (Letter n)} (h : Sh n p x L S) : S.card + 1 = L ∧ 2 ≤ L ∧ L ≤ n - 1 := by
  obtain ⟨E, hE, s, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases len_of hE with h | h
  · exact ⟨h8, by omega, by omega⟩
  · rw [h2] at h; exact absurd h.1 (by simp)

theorem Sh.uniq (hn : 4 ≤ n) {p p' : Vec n × Vec n} {x : ℤ} {L : ℕ} {S : Finset (Letter n)} (h : Sh n p x L S) (h' : Sh n p' x L S) : p = p' := by
  obtain ⟨E, hE, s, y, rfl, hch, h1, h2, h3, h4, h5, _⟩ := h
  obtain ⟨E', hE', s', y', rfl, hch', h1', h2', h3', h4', h5', _⟩ := h'
  have hst : sideStart n E s ≡ sideStart n E' s' [ZMOD 2 * (n : ℤ)] := h3.trans h3'.symm
  have hpos : (ppos E : ℤ) ≡ ppos E' [ZMOD (n : ℤ)] := (start_mod E s).symm.trans ((hst.of_mul_left 2).trans (start_mod E' s'))
  have hEE : E = E' ∧ s = s' := by
    cases E with
    | D v c => simp [isChord] at hch
    | P v L1 =>
      cases E' with
      | D v' c' => simp [isChord] at hch'
      | P v' L2 =>
        have hv := nat_mod_eq (p_mem.1 hE).1 (p_mem.1 hE').1 hpos
        have hLL : L1 = L2 := h2.trans h2'.symm
        subst hv; subst hLL
        exact ⟨rfl, side_eq hn hst⟩
  obtain ⟨rfl, rfl⟩ := hEE
  rw [lab_inj' s h1 h1' (lab_ext h4 h4' (h5.trans h5'.symm))]

/-- two sides of one vertex -/
theorem Sh.two (hn : 4 ≤ n) {p : Vec n × Vec n} {x x' : ℤ} {L L' : ℕ} {S S' : Finset (Letter n)} (h : Sh n p x L S) (h' : Sh n p x' L' S') :
    L' = L ∧ ((x' ≡ x [ZMOD 2 * (n : ℤ)] ∧ S' = S) ∨ (x' ≡ x + n [ZMOD 2 * (n : ℤ)] ∧ S' = S.image (nu n))) := by
  obtain ⟨E, hE, s, y, rfl, _, h1, h2, h3, h4, h5, _⟩ := h
  obtain ⟨E', hE', s', y', e, _, h1', h2', h3', h4', h5', _⟩ := h'
  have hEE : E = E' := (unitProof_BIJ n hn).2.1 hE hE' (congrArg Prod.fst e)
  have hyy : y = y' := congrArg Prod.snd e
  subst hEE; subst hyy
  refine ⟨h2'.symm.trans h2, ?_⟩
  by_cases hs : s' = s
  · subst hs; exact .inl ⟨h3'.symm.trans h3, h5'.symm.trans h5⟩
  · have hs2 : s' = !s := HXL85DN.bool_ne hs
    subst hs2
    refine .inr ⟨h3'.symm.trans ((start_not E s).trans (h3.add_right _)), ?_⟩
    rw [← h5', ← h5, lab_neg, Lt_neg]

/-- the label with the letters `S` -/
def lbS (S : Finset (Letter n)) : Vec n := fun i => if (i, false) ∈ S then 1 else if (i, true) ∈ S then -1 else 0

theorem lbS_val (S : Finset (Letter n)) (i : Fin n) : lbS S i = 0 ∨ lbS S i = 1 ∨ lbS S i = -1 := by unfold lbS; split_ifs <;> simp

theorem lt_lbS {S : Finset (Letter n)} (hS : ∀ i, (i, false) ∈ S → (i, true) ∉ S) : Lt (lbS S) = S := by
  ext ⟨i, b⟩
  rw [mem_Lt]
  simp only [lbS]
  by_cases h1 : (i, false) ∈ S
  · have h2 := hS i h1
    rw [ite_eq_left h1]; cases b <;> simp [sgl, h1, h2]
  · rw [ite_eq_right h1]
    by_cases h2 : (i, true) ∈ S
    · rw [ite_eq_left h2]; cases b <;> simp [sgl, h1, h2]
    · rw [ite_eq_right h2]; cases b <;> simp [sgl, h1, h2]

theorem sh_ex (hn : 4 ≤ n) (x : ℤ) {L : ℕ} (h1 : 2 ≤ L) (h2 : L ≤ n - 1) {S : Finset (Letter n)} (hc : S.card + 1 = L) (hS : ∀ i, (i, false) ∈ S → (i, true) ∉ S) : ∃ p, Sh n p x L S := by
  obtain ⟨v, hv, s, hs⟩ := start_ex hn (fun v => .P v L) (fun _ => rfl) x
  have hl : ∀ i, sideLab (.P v L) (fun i => (if s then -2 else 2) * lbS S i) s i = lbS S i := by
    intro i
    change (if s then (-1 : ℤ) else 1) * (((if s then -2 else 2) * lbS S i) / 2) = lbS S i
    rcases lbS_val S i with h | h | h <;> rw [h] <;> cases s <;> simp
  have hl' : sideLab (.P v L) (fun i => (if s then -2 else 2) * lbS S i) s = lbS S := funext hl
  refine ⟨_, .P v L, p_mem.2 ⟨hv, h1, h2⟩, s, fun i => (if s then -2 else 2) * lbS S i, rfl, rfl, ?_, rfl, hs, ?_, ?_, hc⟩
  · intro _ i
    cases s
    · exact ⟨lbS S i, by simp⟩
    · exact ⟨-lbS S i, by simp⟩
  · rw [hl']; exact lbS_val S
  · rw [hl', lt_lbS hS]

theorem Sh.sd {σ : Finset (Vec n × Vec n)} {p : Vec n × Vec n} (hp : p ∈ σ) {x : ℤ} {L : ℕ} {S : Finset (Letter n)} (h : Sh n p x L S) :
    ∃ ℓ, Sd n σ x L ℓ ∧ Lt ℓ = S ∧ ∀ i, ℓ i = 0 ∨ ℓ i = 1 ∨ ℓ i = -1 := by
  obtain ⟨E, hE, s, y, rfl, _, h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨_, ⟨E, hE, s, y, hp, h2, h3, rfl⟩, h5, h4⟩

theorem ldisj_Lt {ℓ ℓ' : Vec n} (h : ldisj ℓ' ℓ) : Disjoint (Lt ℓ) (Lt ℓ') := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  rw [mem_Lt] at h1 h2
  exact h l.1 (by rw [h2]; cases l.2 <;> simp [sgl]) (by rw [h1, h2])

theorem Lt_ldisj {ℓ ℓ' : Vec n} (hv : ∀ i, ℓ' i = 0 ∨ ℓ' i = 1 ∨ ℓ' i = -1) (h : Disjoint (Lt ℓ) (Lt ℓ')) : ldisj ℓ' ℓ := by
  intro i hi he
  rw [Finset.disjoint_left] at h
  rcases hv i with h1 | h1 | h1
  · exact hi h1
  · exact h (a := (i, false)) (mem_Lt.2 (by change ℓ i = 1; rw [he, h1])) (mem_Lt.2 h1)
  · exact h (a := (i, true)) (mem_Lt.2 (by change ℓ i = -1; rw [he, h1])) (mem_Lt.2 h1)

theorem lsub_Lt {ℓ ℓ' : Vec n} (h : lsub ℓ' ℓ) : Lt ℓ' ⊆ Lt ℓ := by
  intro l hl
  rw [mem_Lt] at hl ⊢
  rw [h l.1 (by rw [hl]; cases l.2 <;> simp [sgl]), hl]

theorem pairD (hn : 4 ≤ n) {σ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) {p p' : Vec n × Vec n} {x x' : ℤ} {L L' : ℕ} {S S' : Finset (Letter n)} (hp : p ∈ σ) (hp' : p' ∈ σ) (h : Sh n p x L S)
    (h' : Sh n p' x' L' S') (hx : x ≤ x') : TA.Tri (2 * n) x L S x' L' S' := by
  obtain ⟨ℓ, d1, rfl, _⟩ := h.sd hp
  obtain ⟨ℓ', d2, rfl, _⟩ := h'.sd hp'
  have l1 := h.len; have l2 := h'.len
  by_cases c1 : x + L ≤ x'
  · refine .inr (.inr ⟨c1, fun h4 => ldisj_Lt (sd_disj hn hσ d1 d2 l1.2.2 l2.2.2 c1 (by push_cast at h4; exact h4))⟩)
  by_cases c2 : x' + L' ≤ x + L
  · exact .inl ⟨c2, lsub_Lt (sd_nest hn hσ d1 d2 l1.2.2 l2.2.2 hx c2)⟩
  by_cases c3 : x' = x
  · exact .inr (.inl ⟨c3, by omega, lsub_Lt (sd_nest hn hσ d2 d1 l2.2.2 l1.2.2 (by omega) (by omega))⟩)
  · exact (sd_cross hn hσ d1 d2 l1.2.2 l2.2.2 (by omega) (by omega) (by omega)).elim

theorem faceD (hn : 4 ≤ n) (σ : Finset (Vec n × Vec n)) (h1 : ∀ p ∈ σ, ∃ x L S, Sh n p x L S)
    (h2 : ∀ p ∈ σ, ∀ p' ∈ σ, ∀ {x L S x' L' S'}, Sh n p x L S → Sh n p' x' L' S' → x ≤ x' → TA.Tri (2 * n) x L S x' L' S') : IsFace n σ := by
  classical
  -- a chord with a vector gives its two sides
  have side : ∀ p ∈ σ, ∀ E ∈ polyElems n, ∀ y, p = (Theta n E, y) → isChord E = true ∧ Ev E y ∧ ∀ s, Sh n p (sideStart n E s) (plen n E) (Lt (sideLab E y s)) ∧ ∀ i, sideLab E y s i = 0 ∨ sideLab E y s i = 1 ∨ sideLab E y s i = -1 := by
    intro p hp E hE y e
    obtain ⟨x, L, S, E', hE', s, y', e', hch, h3, h4, h5, h6, h7, h8⟩ := h1 p hp
    have e2 := e.symm.trans e'
    have hEE : E = E' := (unitProof_BIJ n hn).2.1 hE hE' (congrArg Prod.fst e2)
    have hyy : y = y' := congrArg Prod.snd e2
    subst hEE; subst hyy
    have hv : ∀ s i, sideLab E y s i = 0 ∨ sideLab E y s i = 1 ∨ sideLab E y s i = -1 := by
      intro s1 i
      by_cases hs : s1 = s
      · rw [hs]; exact h6 i
      · rw [HXL85DN.bool_ne hs, lab_neg]; have := h6 i; simp only [Pi.neg_apply]; omega
    refine ⟨hch, h3, fun s1 => ⟨⟨E, hE, s1, y, e, hch, h3, rfl, Int.ModEq.refl _, hv s1, rfl, ?_⟩, hv s1⟩⟩
    by_cases hs : s1 = s
    · rw [hs, h7, h4]; exact h8
    · rw [HXL85DN.bool_ne hs, lab_neg, Lt_neg, Finset.card_image_of_injective _ (nu n).injective, h7, h4]; exact h8
  let f := (polyElems n).filter fun E => ∃ y, (Theta n E, y) ∈ σ
  let y : PE → Vec n := fun E => if h : ∃ y, (Theta n E, y) ∈ σ then h.choose else 0
  have hfE : f ⊆ polyElems n := Finset.filter_subset _ _
  have hy : ∀ E ∈ f, (Theta n E, y E) ∈ σ := by
    intro E hE
    have h := (Finset.mem_filter.1 hE).2
    simp only [y, dite_eq_left h]; exact h.choose_spec
  have sf := fun E hE => side _ (hy E hE) E (hfE hE) (y E) rfl
  have huniq : ∀ E ∈ polyElems n, ∀ z z', (Theta n E, z) ∈ σ → (Theta n E, z') ∈ σ → z = z' := by
    intro E hE z z' h h'
    obtain ⟨_, ev, a1⟩ := side _ h E hE z rfl
    obtain ⟨_, ev', a2⟩ := side _ h' E hE z' rfl
    have c1 := (a1 false).1.len; have c2 := (a2 false).1.len
    have t := h2 _ h _ h' (a1 false).1 (a2 false).1 le_rfl
    have hS : Lt (sideLab E z false) = Lt (sideLab E z' false) := by
      rcases t with t | t | t
      · exact (Finset.eq_of_subset_of_card_le t.2 (by omega)).symm
      · exact Finset.eq_of_subset_of_card_le t.2.2 (by omega)
      · omega
    exact lab_inj' false ev ev' (lab_ext (a1 false).2 (a2 false).2 hS)
  have hcfg : σ = cfg n f y := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, L, S, E, hE, s, z, rfl, _⟩ := h1 p hp
      have hEf : E ∈ f := Finset.mem_filter.2 ⟨hE, _, hp⟩
      rw [huniq E hE z (y E) hp (hy E hEf)]
      exact Finset.mem_image_of_mem _ hEf
    · intro hp
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hp
      exact hy E hE
  -- two sides in one round
  have norm : ∀ x x' : ℤ, ∃ z : ℤ, z ≡ x' [ZMOD 2 * (n : ℤ)] ∧ x ≤ z ∧ z < x + 2 * n := by
    intro x x'
    have e0 := Int.emod_nonneg (x' - x) (show (2 * (n : ℤ)) ≠ 0 by omega)
    have e1 := Int.emod_lt_of_pos (x' - x) (show (0 : ℤ) < 2 * (n : ℤ) by omega)
    have e2 := Int.emod_add_mul_ediv (x' - x) (2 * (n : ℤ))
    exact ⟨x + (x' - x) % (2 * n), Int.modEq_iff_dvd.2 ⟨(x' - x) / (2 * n), by linarith⟩, by omega, by omega⟩
  -- the three relations, in one round, for two members
  have rel : ∀ E ∈ f, ∀ E' ∈ f, ∀ s s', ∀ z : ℤ, z ≡ sideStart n E' s' [ZMOD 2 * (n : ℤ)] → sideStart n E s ≤ z → z < sideStart n E s + 2 * n →
      (z + plen n E' ≤ sideStart n E s + plen n E ∧ Lt (sideLab E' (y E') s') ⊆ Lt (sideLab E (y E) s)) ∨
      (z = sideStart n E s ∧ plen n E ≤ plen n E' ∧ Lt (sideLab E (y E) s) ⊆ Lt (sideLab E' (y E') s')) ∨
      (sideStart n E s + plen n E ≤ z ∧ z + plen n E' ≤ sideStart n E s + 2 * n ∧ Disjoint (Lt (sideLab E (y E) s)) (Lt (sideLab E' (y E') s'))) ∨
      (sideStart n E s + plen n E ≤ z ∧ sideStart n E s + 2 * n + plen n E ≤ z + plen n E' ∧ Lt (sideLab E (y E) s) ⊆ Lt (sideLab E' (y E') s')) := by
    intro E hE E' hE' s s' z hz z1 z2
    have a1 := (sf E hE).2.2 s; have a2 := (sf E' hE').2.2 s'
    have b2 : Sh n (Theta n E', y E') z (plen n E') _ := a2.1.per hz
    have b1 : Sh n (Theta n E, y E) (sideStart n E s + 2 * n) (plen n E) _ := a1.1.per (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
    have t1 := h2 _ (hy E hE) _ (hy E' hE') a1.1 b2 z1
    have t2 := h2 _ (hy E' hE') _ (hy E hE) b2 b1 (by omega)
    rcases t1 with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2⟩
    · exact .inl ⟨c1, c2⟩
    · exact .inr (.inl ⟨c1, by omega, c3⟩)
    · rcases t2 with ⟨d1, d2⟩ | ⟨d1, _⟩ | ⟨d1, _⟩
      · exact .inr (.inr (.inr ⟨c1, by omega, d2⟩))
      · omega
      · exact .inr (.inr (.inl ⟨c1, by omega, c2 (by push_cast; omega)⟩))
  have hcomp : IsCompat n f := by
    intro E hE E' hE' hne
    refine (FZDP.unitProof_FZDP n hn E (hfE hE) E' (hfE hE') hne).2 ?_
    have hch := (sf E hE).1; have hch' := (sf E' hE').1
    have gen : ((chords n E).all fun g => (chords n E').all fun h => !DNM4A.cross n g h) = true := by
      rw [List.all_eq_true]
      intro g hg
      rw [List.all_eq_true]
      intro g' hg'
      obtain ⟨⟨s, hs⟩, e1⟩ := chord_start hg
      obtain ⟨⟨s', hs'⟩, e2⟩ := chord_start hg'
      have l1 := ((sf E hE).2.2 s).1.len; have l2 := ((sf E' hE').2.2 s').1.len
      obtain ⟨z, z0, z1, z2⟩ := norm (sideStart n E s) (sideStart n E' s')
      have r := rel E hE E' hE' s s' z z0 z1 z2
      have c0 : DNM4A.cross n (sideStart n E s, sideStart n E s + plen n E) (z, z + plen n E') = false := by
        rcases r with r | r | r | r
        · exact no_cross hn (by omega) (by omega) (by omega) (by omega) (.inl ⟨z1, r.1⟩)
        · exact no_cross hn (by omega) (by omega) (by omega) (by omega) (.inr (.inl ⟨by omega, by omega⟩))
        · exact no_cross hn (by omega) (by omega) (by omega) (by omega) (.inr (.inr ⟨r.1, r.2.1⟩))
        · have h3 := no_cross hn (x := sideStart n E s) (y := z - 2 * n) (L := plen n E) (L' := plen n E') (by omega) (by omega) (by omega) (by omega) (.inr (.inl ⟨by omega, by omega⟩))
          rw [← h3]
          exact cross_shift (sideStart n E s) (sideStart n E s) z (z - 2 * n) _ _ (Int.ModEq.refl _) (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
      rw [e1, e2]
      have h4 : DNM4A.cross n (g.1, g.1 + plen n E) (g'.1, g'.1 + plen n E') = DNM4A.cross n (sideStart n E s, sideStart n E s + plen n E) (z, z + plen n E') :=
        cross_shift _ _ _ _ _ _ hs.symm (hs'.symm.trans z0.symm)
      rw [h4, c0]; rfl
    cases E with
    | D v c => simp [isChord] at hch
    | P v L =>
      cases E' with
      | D v c => simp [isChord] at hch'
      | P v' L' => exact gen
  have nod : ∀ E ∈ f, isChord E = false → False := fun E hE h => by rw [(sf E hE).1] at h; exact absurd h (by simp)
  rw [hcfg]
  refine (unitProof_VECD unitProof_BIJ unitProof_POLYS FZDP.unitProof_FZDP n hn f hfE hcomp y).2 ⟨⟨?_, fun E hE hch => (nod E hE hch).elim⟩, ?_, ?_, ?_, ?_, fun E hE hch => (nod E hE hch).elim⟩
  · intro E hE
    obtain ⟨hE, hch⟩ := Finset.mem_filter.1 hE
    obtain ⟨_, hev, a⟩ := sf E hE
    obtain ⟨a1, r3⟩ := a false
    have key : ∀ i, sideLab E (y E) false i = y E i / 2 := fun i => by simp [sideLab, hch, lab]
    have hz : ∀ i, y E i = 2 * sideLab E (y E) false i := fun i => by obtain ⟨q, hq⟩ := hev hch i; rw [key, hq]; omega
    refine ⟨fun i => ?_, ?_⟩
    · rw [hz]; rcases r3 i with h | h | h <;> rw [h] <;> simp
    · rw [show (Finset.univ.filter fun i => y E i ≠ 0) = Finset.univ.filter fun i => sideLab E (y E) false i ≠ 0 by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hz]; simp]
      rw [cnt_Lt r3]; have := a1.len; omega
  · intro E hE E' hE' s s'
    obtain ⟨hE, hch⟩ := Finset.mem_filter.1 hE
    obtain ⟨hE', hch'⟩ := Finset.mem_filter.1 hE'
    have a1 := (sf E hE).2.2 s; have a2 := (sf E' hE').2.2 s'
    have l1 := a1.1.len; have l2 := a2.1.len
    obtain ⟨z, z0, z1, z2⟩ := norm (sideStart n E s) (sideStart n E' s')
    have r := rel E hE E' hE' s s' z z0 z1 z2
    have f1 : far n E s = arc n (sideStart n E s) (plen n E) := far_of rfl (Int.ModEq.refl _)
    have f2 : far n E' s' = arc n z (plen n E') := far_of rfl z0.symm
    have e1 : sideLab E (y E) s = lab (y E) s := by funext i; simp [sideLab, hch]
    have e2 : sideLab E' (y E') s' = lab (y E') s' := by funext i; simp [sideLab, hch']
    rw [← e1, ← e2, f1, f2]
    constructor
    · intro hsub
      -- the first edge and the last edge of the second side lie in the first
      have q1 := (mem_arc_iff hn (a := sideStart n E s) (z := z) (L := plen n E) (by omega) (by omega)).1 (hsub (mem_arc le_rfl (by omega)))
      have q2 : z + plen n E' ≤ sideStart n E s + plen n E := by
        by_contra hc
        have h3 := (mem_arc_iff hn (a := sideStart n E s) (z := z + plen n E' - 1) (L := plen n E) (by omega) (by omega)).1 (hsub (mem_arc (by omega) (by omega)))
        omega
      rcases r with r | r | r | r
      · exact sub_lsub a2.2 r.2
      · have : Lt (sideLab E' (y E') s') = Lt (sideLab E (y E) s) := (Finset.eq_of_subset_of_card_le r.2.2 (by have := a1.1.len; have := a2.1.len; omega)).symm
        exact sub_lsub a2.2 this.le
      · omega
      · omega
    · intro hdis
      rw [Finset.disjoint_left] at hdis
      rcases r with r | r | r | r
      · exact (hdis (mem_arc le_rfl (by omega)) (mem_arc (z := z) (by omega) (by omega))).elim
      · exact (hdis (mem_arc le_rfl (by omega)) (mem_arc (z := z) (by omega) (by omega))).elim
      · exact Lt_ldisj a2.2 r.2.2
      · exfalso
        have h3 : edge n (sideStart n E s) ∈ arc n z (plen n E') := by
          have : arc n z (plen n E') = arc n (z - 2 * n) (plen n E') := arc_shift n _ _ _ (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
          rw [this]; exact mem_arc (by omega) (by omega)
        exact hdis h3 (mem_arc le_rfl (by omega))
  · rintro ⟨⟨E, hE, h⟩, _⟩; exact (nod E hE h).elim
  · rintro ⟨⟨E, hE, h⟩, _⟩; exact (nod E hE h).elim
  · intro v h0 _; exact (nod _ h0 rfl).elim
where
  cross_shift (x x' z z' : ℤ) (L L' : ℕ) (h : x ≡ x' [ZMOD 2 * (n : ℤ)]) (h' : z ≡ z' [ZMOD 2 * (n : ℤ)]) : DNM4A.cross n (x, x + L) (z, z + L') = DNM4A.cross n (x', x' + L) (z', z' + L') := by
    have mod_form (a b : ℤ) : Int.emod a b = a % b := rfl
    have e1 : (z - x) % (2 * (n : ℤ)) = (z' - x') % (2 * (n : ℤ)) := h'.sub h
    have e2 : (z + L' - x) % (2 * (n : ℤ)) = (z' + L' - x') % (2 * (n : ℤ)) := (h'.add_right _).sub h
    simp only [DNM4A.cross, inArc, outArc, mod_form, add_sub_cancel_left, e1, e2]

end L85Row.TD

namespace L85Row.TD

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM4AAux DNM1Aux DNM4BAux
open HXL85DN (Sd Ev Lt Mv lact nu sgl mem_Lt len_of start_not lab_neg lab_ext lab_inj' start_mod nat_mod_eq side_eq start_ex Lt_act Lt_neg nu_sq nu_comm nu_even
  sd_one sd_diam sd_anti sd_congr sd_move ev_face elem_of pair_good bool_ne)

variable {n : ℕ}

/-- two labels of a diameter place agree if the face has a diameter at another place -/
theorem uniq_diam (hn : 4 ≤ n) {σ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) {x x3 : ℤ} {ℓ ℓ' ℓ3 : Vec n} (h : Sd n σ x n ℓ) (h' : Sd n σ x n ℓ') (h3 : Sd n σ x3 n ℓ3) (hx : x < x3) (hx' : x3 < x + n) : ℓ = ℓ' := by
  obtain ⟨f, y, hf, hc, hfy, hy, hg⟩ := pair_good hn hσ
  have r : ∀ (v c : ℕ) (s : Bool), sideStart n (.D v c) s ≡ v [ZMOD (n : ℤ)] := by
    intro v c s
    have : wrep n (.D v c) ≡ v [ZMOD (n : ℤ)] := rep_mod n (.D v c)
    unfold sideStart; split_ifs
    · simpa using this.add_right (n : ℤ)
    · simpa using this
  have col : ∀ (E : PE) (hE : E ∈ polyElems n) (s : Bool) (z : Vec n), (Theta n E, z) ∈ σ → plen n E = n → sideStart n E s ≡ x [ZMOD 2 * (n : ℤ)] →
      ∀ (E' : PE) (_ : E' ∈ polyElems n) (s' : Bool) (z' : Vec n), (Theta n E', z') ∈ σ → plen n E' = n → sideStart n E' s' ≡ x3 [ZMOD 2 * (n : ℤ)] → dcol E = dcol E' := by
    intro E hE s z e1 e2 e3 E' hE' s' z' e1' e2' e3'
    have hEf := ((hy E hE z).1 e1).1
    have hEf' := ((hy E' hE' z').1 e1').1
    cases E with
    | P v L => have := (p_mem.1 hE).2; simp only [plen] at e2; omega
    | D v c =>
    cases E' with
    | P v L => have := (p_mem.1 hE').2; simp only [plen] at e2'; omega
    | D v' c' =>
    by_cases hne : PE.D v c = PE.D v' c'
    · rw [hne]
    have hok := (FZDP.unitProof_FZDP n hn _ hE _ hE' hne).1 (hc _ hEf _ hEf' hne)
    have hvv : v ≠ v' := by
      rintro rfl
      have q1 := (e3.of_mul_left 2).symm.trans ((r v c s).trans ((r v c' s').symm.trans (e3'.of_mul_left 2)))
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 q1
      have : 0 < (n : ℤ) * k := by omega
      have hk0 : 0 < k := by
        by_contra h0
        have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ n by omega) (show k ≤ 0 by omega); omega
      have : (n : ℤ) * 1 ≤ n * k := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    simp only [polyCompat, hvv, decide_false, Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1
  obtain ⟨E, hE, s1, z, e1, e2, e3, rfl⟩ := h
  obtain ⟨E', hE', s1', z', e1', e2', e3', rfl⟩ := h'
  obtain ⟨E3, hE3, s3, z3, q1, q2, q3, _⟩ := h3
  have c1 := col E hE s1 z e1 e2 e3 E3 hE3 s3 z3 q1 q2 q3
  have c2 := col E' hE' s1' z' e1' e2' e3' E3 hE3 s3 z3 q1 q2 q3
  have hst := e3.trans e3'.symm
  have hEE : E = E' := by
    cases E with
    | P v L => have := (p_mem.1 hE).2; simp only [plen] at e2; omega
    | D v c =>
    cases E' with
    | P v L => have := (p_mem.1 hE').2; simp only [plen] at e2'; omega
    | D v' c' =>
      have hcc : c = c' := c1.trans c2.symm
      subst hcc
      have h5 : (v : ℤ) ≡ v' [ZMOD (n : ℤ)] := (r v c s1).symm.trans ((hst.of_mul_left 2).trans (r v' c s1'))
      rw [nat_mod_eq (d_mem.1 hE).1 (d_mem.1 hE').1 h5]
  subst hEE
  have hz : z = z' := ((hy E hE z).1 e1).2.trans ((hy E hE z').1 e1').2.symm
  subst hz
  rw [side_eq hn hst]

/-- a natural exponent for an integer exponent -/
theorem nat_exp {X : Type} [Fintype X] [DecidableEq X] (g : Equiv.Perm X) (s : ℤ) {e : ℕ} (he : 1 ≤ e) : ∃ m : ℕ, g ^ s = g ^ m ∧ ∃ c : ℤ, (m : ℤ) = s + e * c := by
  have ho : 0 < orderOf g := orderOf_pos g
  have hq : (0 : ℤ) < (orderOf g * e : ℕ) := by have := Nat.mul_pos ho (show 0 < e by omega); omega
  have e0 := Int.emod_nonneg s hq.ne'
  have e2 := Int.emod_add_mul_ediv s ((orderOf g * e : ℕ) : ℤ)
  refine ⟨(s % ((orderOf g * e : ℕ) : ℤ)).toNat, ?_, -(orderOf g * (s / ((orderOf g * e : ℕ) : ℤ))), ?_⟩
  · rw [← zpow_natCast, Int.toNat_of_nonneg e0]
    conv_lhs => rw [← e2]
    rw [zpow_add, Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  · rw [Int.toNat_of_nonneg e0]; push_cast at e2 ⊢; linarith

section Dyn

variable {M d : ℕ} {j' : ℤ} {w : SPerm n} {T : Vec n × Vec n → Vec n × Vec n} (hn : 4 ≤ n) (hM : 1 ≤ M) (hd : 2 ≤ d) (hnM : n = M * d) (hT : Mv T (M * j') (spAct w))
include hn hM hd hnM hT

/-- the sides of the diameters of an invariant face move with the group -/
theorem diam_move {σ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) (hinv : σ.image T = σ) {x : ℤ} {ℓ : Vec n} (h : Sd n σ x n ℓ) (s b : ℤ) :
    ∃ ℓ', Sd n σ (x + M * (s * j' + b * d)) n ℓ' ∧ Lt ℓ' = (Lt ℓ).image (GA (lact w) (nu n) s b) := by
  have hnz : (n : ℤ) = M * d := by rw [hnM]; push_cast; ring
  have hb : ∃ ℓ', Sd n σ (x + b * n) n ℓ' ∧ Lt ℓ' = (Lt ℓ).image (nu n ^ b) := by
    rcases Int.even_or_odd' b with ⟨c, rfl | rfl⟩
    · refine ⟨ℓ, sd_congr h (Int.modEq_iff_dvd.2 ⟨c, by ring⟩), ?_⟩
      rw [nu_even]; simp
    · refine ⟨-ℓ, sd_congr (sd_anti h) (Int.modEq_iff_dvd.2 ⟨c, by ring⟩), ?_⟩
      rw [zpow_add_one, nu_even, one_mul, Lt_neg]
  obtain ⟨ℓ1, h1, h2⟩ := hb
  have hnat : ∀ m : ℕ, ∃ ℓ', Sd n σ (x + b * n + m * (M * j')) n ℓ' ∧ Lt ℓ' = (Lt ℓ1).image (lact w ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨ℓ1, by simpa using h1, by simp⟩
    | succ m ih =>
      obtain ⟨ℓ', h3, h4⟩ := ih
      refine ⟨spAct w ℓ', ?_, ?_⟩
      · have := sd_move hn hσ hT hinv h3
        rwa [show x + b * n + (m : ℤ) * (M * j') + M * j' = x + b * n + ((m + 1 : ℕ) : ℤ) * (M * j') by push_cast; ring] at this
      · rw [Lt_act, h4, Finset.image_image, pow_succ']; rfl
  obtain ⟨m, q1, c, q2⟩ := nat_exp (lact w) s (e := 2 * d) (by omega)
  obtain ⟨ℓ', h3, h4⟩ := hnat m
  refine ⟨ℓ', sd_congr h3 (Int.modEq_iff_dvd.2 ⟨-(c * j'), ?_⟩), ?_⟩
  · rw [q2, hnz]; push_cast; ring
  · rw [h4, h2, Finset.image_image]; unfold GA; rw [q1]; rfl

/-- **no diameters**: if some signed coordinate is not free, an invariant face has no diameter -/
theorem no_diam (co : IsCoprime j' (d : ℤ)) (hcen : ∃ l s b, GA (lact w) (nu n) s b l = l ∧ ((s * j' + b * (d : ℤ) : ℤ) : ZMod (2 * d)) ≠ 0) {σ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) (hinv : σ.image T = σ)
    {x : ℤ} {ℓ : Vec n} (h : Sd n σ x n ℓ) : False := by
  have hnz : (n : ℤ) = M * d := by rw [hnM]; push_cast; ring
  have hMn : (M : ℤ) < n := by rw [hnz]; nlinarith [show (1 : ℤ) ≤ M by exact_mod_cast hM, show (2 : ℤ) ≤ d by exact_mod_cast hd]
  obtain ⟨l0, s0, b0, hl0, hk0⟩ := hcen
  obtain ⟨x0, y0, hxy⟩ := co
  -- one label at each place
  have ex : ∀ k : ℤ, ∃ ℓ', Sd n σ (x + M * k) n ℓ' := by
    intro k
    obtain ⟨ℓ', h1, _⟩ := diam_move hn hM hd hnM hT hσ hinv h (k * x0) (k * y0)
    exact ⟨ℓ', by rwa [show k * x0 * j' + k * y0 * (d : ℤ) = k by linear_combination k * hxy] at h1⟩
  choose L hL using ex
  have un : ∀ (k : ℤ) {ℓ'}, Sd n σ (x + M * k) n ℓ' → ℓ' = L k := by
    intro k ℓ' h1
    refine uniq_diam hn hσ h1 (hL k) (hL (k + 1)) ?_ ?_ <;> [skip; skip] <;> rw [show x + (M : ℤ) * (k + 1) = x + M * k + M by ring] <;> omega
  have full : ∀ k i, L k i = 1 ∨ L k i = -1 := by
    intro k
    rcases sd_one hn hσ (hL k) with h1 | h1
    · omega
    · exact h1.2
  let F : ℤ → Prop := fun k => l0 ∈ Lt (L k)
  have per : ∀ k, F (k + (s0 * j' + b0 * d)) ↔ F k := by
    intro k
    obtain ⟨ℓ', h1, h2⟩ := diam_move hn hM hd hnM hT hσ hinv (hL k) s0 b0
    rw [show x + (M : ℤ) * k + M * (s0 * j' + b0 * d) = x + M * (k + (s0 * j' + b0 * d)) by ring] at h1
    have h3 := un _ h1
    simp only [F]
    rw [← h3, h2, Finset.mem_image]
    constructor
    · rintro ⟨l, h4, h5⟩
      rw [← (GA (lact w) (nu n) s0 b0).injective (h5.trans hl0.symm)]; exact h4
    · intro h4; exact ⟨l0, h4, hl0⟩
  have anti : ∀ k, F (k + d) ↔ ¬ F k := by
    intro k
    have h1 := sd_anti (hL k)
    rw [show x + (M : ℤ) * k + n = x + M * (k + d) by rw [hnz]; ring] at h1
    have h3 := un _ h1
    simp only [F]
    rw [← h3, mem_Lt, mem_Lt, Pi.neg_apply]
    rcases full k l0.1 with h4 | h4 <;> rw [h4] <;> cases l0.2 <;> simp [sgl]
  have exact3 : ∀ a b c : ℤ, a < b → b < c → c < a + d → F a → ¬ F b → F c → False := by
    intro a b c h1 h2 h3 fa fb fc
    have m : ∀ {u v : ℤ}, u < v → (M : ℤ) * u < M * v := fun h => mul_lt_mul_of_pos_left h (by omega)
    have m3 : (M : ℤ) * (a + d) = M * a + n := by rw [hnz]; ring
    have k1 := m h1; have k2 := m h2; have k3 := m h3
    have c1 := sd_diam hn hσ (hL a) (hL b) (by omega) (by omega)
    have c2 := sd_diam hn hσ (hL b) (hL c) (by omega) (by omega)
    have c3 := sd_diam hn hσ (hL a) (hL c) (by omega) (by omega)
    have sub : (Finset.univ.filter fun i => L a i ≠ L c i) ⊆ (Finset.univ.filter fun i => L a i ≠ L b i) ∪ (Finset.univ.filter fun i => L b i ≠ L c i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra hc
      push Not at hc
      exact hi (hc.1.trans hc.2)
    have hin : l0.1 ∈ (Finset.univ.filter fun i => L a i ≠ L b i) ∩ (Finset.univ.filter fun i => L b i ≠ L c i) := by
      have q1 := mem_Lt.1 fa; have q2 := mem_Lt.1 fc
      have q3 : L b l0.1 ≠ sgl l0.2 := fun h => fb (mem_Lt.2 h)
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [q1]; exact q3.symm, by rw [q2]; exact q3⟩
    have hu := Finset.card_union_add_card_inter (Finset.univ.filter fun i => L a i ≠ L b i) (Finset.univ.filter fun i => L b i ≠ L c i)
    have hp := Finset.card_pos.2 ⟨_, hin⟩
    have hs := Finset.card_le_card sub
    omega
  -- a place where the token leaves
  have leave : ∃ k, F k ∧ ¬ F (k + 1) := by
    by_contra hc
    push Not at hc
    have up : ∀ k, F k → ∀ m : ℕ, F (k + m) := by
      intro k hk m
      induction m with
      | zero => simpa using hk
      | succ m ih => have := hc _ ih; rwa [show k + (m : ℤ) + 1 = k + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
    by_cases h0 : F 0
    · exact (anti 0).1 (up 0 h0 d) h0
    · have h1 := (anti 0).2 h0
      have h2 := up _ h1 d
      exact (anti _).1 h2 h1
  obtain ⟨k, fk, fk1⟩ := leave
  have low : ∀ m : ℤ, 1 ≤ m → m ≤ d → ¬ F (k + m) := by
    intro m h1 h2 h3
    by_cases e1 : m = 1
    · subst e1; exact fk1 h3
    by_cases e2 : m = d
    · subst e2; exact (anti k).1 h3 fk
    · exact exact3 k (k + 1) (k + m) (by omega) (by omega) (by omega) fk fk1 h3
  have high : ∀ m : ℤ, d + 1 ≤ m → m ≤ 2 * d → F (k + m) := by
    intro m h1 h2
    have := (anti (k + (m - d))).2 (low (m - d) (by omega) (by omega))
    rwa [show k + (m - d) + (d : ℤ) = k + m by ring] at this
  have per2 : ∀ (k c : ℤ), F (k + 2 * d * c) ↔ F k := by
    have one : ∀ k, F (k + 2 * d) ↔ F k := by
      intro k
      rw [show k + 2 * (d : ℤ) = k + d + d by ring, anti, anti, not_not]
    have nn : ∀ (m : ℕ) (k : ℤ), F (k + 2 * d * m) ↔ F k := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m ih => intro k; rw [show k + 2 * (d : ℤ) * ((m + 1 : ℕ) : ℤ) = k + 2 * d * m + 2 * d by push_cast; ring, one, ih]
    intro k c
    rcases Int.le_total 0 c with hc | hc
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc; exact nn m k
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
      have := nn m (k + 2 * d * c)
      rw [← this, ← hm]; congr! 1; ring
  set r0 := s0 * j' + b0 * (d : ℤ) with hr0
  have e0 := Int.emod_nonneg r0 (show (2 * (d : ℤ)) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos r0 (show (0 : ℤ) < 2 * d by omega)
  have e2 := Int.emod_add_mul_ediv r0 (2 * (d : ℤ))
  have e3 : r0 % (2 * (d : ℤ)) ≠ 0 := by
    intro h0
    apply hk0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    exact Int.dvd_of_emod_eq_zero h0
  set r := r0 % (2 * (d : ℤ)) with hr
  have perr : ∀ k, F (k + r) ↔ F k := by
    intro k
    rw [← per2 (k + r) (r0 / (2 * d)), show k + r + 2 * (d : ℤ) * (r0 / (2 * d)) = k + r0 by linarith]
    exact per k
  have h1 : F (k + r) := (perr k).2 fk
  have h2 : d + 1 ≤ r := by
    by_contra h3
    exact low r (by omega) (by omega) h1
  have h3 := high (r + 1) (by omega) (by omega)
  exact fk1 ((perr (k + 1)).1 (by rwa [show k + (r + 1) = k + 1 + r by ring] at h3))

/-- the map on the sides of chords -/
theorem sh_T {p : Vec n × Vec n} {x : ℤ} {L : ℕ} {S : Finset (Letter n)} (h : Sh n p x L S) : Sh n (T p) (x + M * j') L (S.image (lact w)) := by
  have hl := h.len
  obtain ⟨E, hE, s, y, rfl, hch, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨E', hE', y', hy', e, l, hs⟩ := hT E hE y h1
  obtain ⟨s', q1, q2⟩ := hs s
  refine ⟨E', hE', s', y', e, ?_, hy', l.trans h2, q1.trans (h3.add_right _), fun i => ?_, ?_, ?_⟩
  · rcases len_of hE' with h | h
    · exact h.1
    · omega
  · rw [q2]; change (if w.2 i then (-1 : ℤ) else 1) * sideLab E y s (w.1.symm i) = 0 ∨ _ ∨ _
    rcases h4 (w.1.symm i) with h | h | h <;> split_ifs <;> simp [spAct, *]
  · rw [q2, Lt_act, h5]
  · rw [Finset.card_image_of_injective _ (lact w).injective]; exact h6

omit hn hM hd hnM hT in
theorem Sh.flip {p : Vec n × Vec n} {x : ℤ} {L : ℕ} {S : Finset (Letter n)} (h : Sh n p x L S) : Sh n p (x + n) L (S.image (nu n)) := by
  obtain ⟨E, hE, s, y, h0, hch, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨E, hE, !s, y, h0, hch, h1, h2, (start_not E s).trans (h3.add_right _), fun i => ?_, by rw [lab_neg, Lt_neg, h5], by rw [Finset.card_image_of_injective _ (nu n).injective]; exact h6⟩
  rw [lab_neg]; have := h4 i; simp only [Pi.neg_apply]; omega

theorem modelD {Y : Finset (Finset (Vec n × Vec n))} (hbox : ∀ σ, σ ∈ Y ↔ IsFace n σ) (hdown : ∀ σ ∈ Y, ∀ σ' ⊆ σ, σ' ∈ Y) (co : IsCoprime j' (d : ℤ))
    (hcen : ∃ l s b, GA (lact w) (nu n) s b l = l ∧ ((s * j' + b * (d : ℤ) : ℤ) : ZMod (2 * d)) ≠ 0) :
    CutModel Y (fun s => s.image T = s) (2 * n) M (2 * d) j' d (lact w) (nu n) (Sh n) := by
  have hnz : (n : ℤ) = M * d := by rw [hnM]; push_cast; ring
  have hMn : 2 * M ≤ n := by rw [hnM, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hd
  have tT := @sh_T n M d j' w T hn hM hd hnM hT
  refine
    { hN := by rw [hnM]; ring
      hM := hM
      he := by omega
      co := by obtain ⟨x, y, h⟩ := co; exact ⟨x, y, 0, by linear_combination h⟩
      comm := nu_comm w
      per := fun h hx => h.per (by push_cast at hx; exact hx)
      uniq := fun h h' => h.uniq hn h'
      card := fun h => ⟨h.len.1, h.len.2.1⟩
      pos := ?_
      ex := ?_
      down := hdown
      pair := by intro σ hσ p p' x L S x' L' S' hp hp' h h' _ _ hx; exact pairD hn ((hbox σ).1 hσ) hp hp' h h' hx
      face := ?_
      short := ?_
      mv := ?_
      mvc := ?_ }
  · intro p x L S x' L' S' h h' _ _ _
    obtain ⟨h1, h2 | h2⟩ := h.two hn h'
    · refine ⟨h1, 0, 0, ?_, ?_⟩
      · push_cast; simpa using h2.1
      · rw [h2.2, GA_zero]; simp
    · refine ⟨h1, 0, 1, ?_, ?_⟩
      · push_cast; rw [show x + (M : ℤ) * (0 * j' + 1 * d) = x + n by rw [hnz]; ring]; exact h2.1
      · have e : GA (lact w) (nu n) 0 1 = nu n := by simp [GA]
        rw [h2.2, e]
  · intro x L S h1 h2 h3 hadm
    refine sh_ex hn x h1 (by omega) h3 fun i hi hi' => ?_
    have h4 := hadm 0 1 (by
      intro h0
      have : ((0 * j' + 1 * (d : ℤ) : ℤ) : ZMod (2 * d)) = ((d : ℕ) : ZMod (2 * d)) := by push_cast; ring
      rw [this, ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd (by omega) h0) (by omega))
    refine Finset.disjoint_left.1 h4 hi' (Finset.mem_image.2 ⟨(i, false), hi, ?_⟩)
    simp [GA, nu]
  · intro σ h1 h2
    refine (hbox σ).2 (faceD hn σ (fun p hp => ?_) fun p hp p' hp' x L S x' L' S' h h' hx => ?_)
    · obtain ⟨x, L, S, h, _⟩ := h1 p hp; exact ⟨x, L, S, h⟩
    · exact h2 p hp p' hp' h h' (by have := h.len; omega) (by have := h'.len; omega) hx
  · intro σ hσ hinv p hp
    have hf := (hbox σ).1 hσ
    obtain ⟨E, hE, hpE⟩ := elem_of hn hf hp
    have hp' : (Theta n E, p.2) ∈ σ := hpE ▸ hp
    have hsd : Sd n σ (sideStart n E false) (plen n E) (sideLab E p.2 false) := ⟨E, hE, false, p.2, hp', rfl, Int.ModEq.refl _, rfl⟩
    rcases len_of hE with h | h
    · rcases sd_one hn hf hsd with g | g
      · refine ⟨_, _, _, ⟨E, hE, false, p.2, hpE, h.1, ev_face hn hf hE hp', rfl, Int.ModEq.refl _, g.2.2.1, rfl, ?_⟩, by omega⟩
        rw [← HXL85DN.cnt_Lt g.2.2.1, g.2.2.2]; omega
      · omega
    · rw [h.2] at hsd
      exact (no_diam hn hM hd hnM hT co hcen hf hinv hsd).elim
  · intro σ hσ hinv p x L S hp h _ s b
    have it1 : ∀ (m : ℕ) (p : Vec n × Vec n) (x : ℤ) (S : Finset (Letter n)), p ∈ σ → Sh n p x L S → ∃ p' ∈ σ, Sh n p' (x + M * (m * j')) L (S.image (lact w ^ m)) := by
      intro m
      induction m with
      | zero => intro p x S hp h; exact ⟨p, hp, by simpa using h⟩
      | succ m ih =>
        intro p x S hp h
        obtain ⟨p', hp', h'⟩ := ih p x S hp h
        refine ⟨T p', hinv ▸ Finset.mem_image_of_mem T hp', ?_⟩
        have := tT h'
        rw [Finset.image_image] at this
        convert this using 1
        · push_cast; ring
        · rw [pow_succ']; rfl
    have hb : Sh n p (x + b * n) L (S.image (nu n ^ b)) := by
      rcases Int.even_or_odd' b with ⟨c, rfl | rfl⟩
      · rw [nu_even]
        have := h.per (x' := x + 2 * c * n) (Int.modEq_iff_dvd.2 ⟨-c, by ring⟩)
        simpa using this
      · rw [zpow_add_one, nu_even, one_mul]
        exact h.flip.per (Int.modEq_iff_dvd.2 ⟨-c, by ring⟩)
    obtain ⟨m, q1, c, q2⟩ := nat_exp (lact w) s (e := 2 * d) (by omega)
    obtain ⟨p', hp', h'⟩ := it1 m p _ _ hp hb
    refine ⟨p', hp', ?_⟩
    rw [Finset.image_image] at h'
    have e5 : S.image (GA (lact w) (nu n) s b) = S.image (⇑(lact w ^ m) ∘ ⇑(nu n ^ b)) := by unfold GA; rw [q1]; rfl
    rw [e5]
    refine h'.per (Int.modEq_iff_dvd.2 ⟨c * j', ?_⟩)
    rw [q2, hnz]; push_cast; ring
  · intro σ hσ h
    have hm : ∀ p ∈ σ, T p ∈ σ := by
      intro p hp
      obtain ⟨x, L, S, a1, _, a3⟩ := h p hp
      obtain ⟨p', hp', a4⟩ := a3 1 0
      have a5 := tT a1
      have : GA (lact w) (nu n) 1 0 = lact w := by simp [GA]
      rw [this, show (1 : ℤ) * j' + 0 * (d : ℤ) = j' by ring] at a4
      rw [a5.uniq hn a4]; exact hp'
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy; exact hm p hp
    · rw [Finset.card_image_of_injOn]
      intro p hp p' hp' e
      obtain ⟨x, L, S, a1, _⟩ := h p (Finset.mem_coe.1 hp)
      obtain ⟨x', L', S', a2, _⟩ := h p' (Finset.mem_coe.1 hp')
      have b1 := tT a1
      have b2 := tT a2
      rw [← e] at b2
      obtain ⟨rfl, c1 | c1⟩ := b1.two hn b2
      · have hx : x' ≡ x [ZMOD 2 * (n : ℤ)] := c1.1.add_right_cancel' _
        have hS := Finset.image_injective (lact w).injective c1.2
        subst hS
        exact (a1.per hx).uniq hn a2
      · have hx : x' ≡ x + n [ZMOD 2 * (n : ℤ)] := by
          refine Int.ModEq.add_right_cancel' (M * j') (c1.1.trans ?_)
          rw [show x + (M : ℤ) * j' + n = x + n + M * j' by ring]
        have hS : S' = S.image (nu n) := by
          refine Finset.image_injective (lact w).injective ?_
          rw [c1.2, Finset.image_image, Finset.image_image]
          congr 1; funext l; exact (Equiv.congr_fun (nu_comm w).eq l).symm
        subst hS
        exact ((a1.flip).per hx).uniq hn a2

end Dyn

end L85Row.TD

/-! ### Type D: the rows with an exponent that `n` does not divide -/

namespace L85Row

open F16 F18 HXL85CYC
open DNM1 DNM2 DNM4A DNM4B DNM5 DNM4AAux DNM1Aux DNM9
open HXL85DN (lact nu sgl TM mv_TM bridge_R nu_comm Sat lv1 lv1_pow lv1_inj)
open private even_realisation from Library.StepsL1l.M074

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- saturated or not, they are pure and shellable. -/
theorem rowsD_ndvd {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W] {M' : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M' W} (hD : IsTypeD n M') (χ : Bicolouring cs) {φ : W → SPerm n} (hφ : IsSP n cs φ)
    (j : ℕ) (hnj : ¬ n ∣ j) (u : W) : SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  classical
  by_cases hsat : L85Cor2.Saturated φ j u
  · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := HXL85DN.cor2 n hn W M' cs hD χ φ hφ j u hnj hsat
    exact h
  have hg0 : 0 < n.gcd j := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨d, hd⟩ : n.gcd j ∣ n := Nat.gcd_dvd_left _ _
  obtain ⟨j1, hj1⟩ : n.gcd j ∣ j := Nat.gcd_dvd_right _ _
  have hco : Nat.Coprime d j1 := by
    have h := Nat.coprime_div_gcd_div_gcd hg0
    rwa [Nat.div_eq_of_eq_mul_right hg0 hd, Nat.div_eq_of_eq_mul_right hg0 hj1] at h
  set M := n.gcd j with hMd
  have hd2 : 2 ≤ d := by
    by_contra h
    have h3 : d = 0 ∨ d = 1 := by clear_value M; omega
    rcases h3 with h3 | h3
    · rw [h3] at hd; omega
    · rw [h3, mul_one] at hd; exact hnj (hd ▸ Nat.gcd_dvd_right n j)
  obtain ⟨rev, V, hinj, faces, hT, hkeep⟩ := bridge_R hn hD χ hφ
  let ε : ℤ := if rev then -1 else 1
  have hε : ε = 1 ∨ ε = -1 := by cases rev <;> simp [ε]
  have hj' : (M : ℤ) * ((j1 : ℤ) * ε) = j * ε := by
    have : (j : ℤ) = M * j1 := by exact_mod_cast hj1
    rw [← mul_assoc, ← this]
  have hco' : IsCoprime ((j1 : ℤ) * ε) (d : ℤ) := by
    have h1 : IsCoprime (j1 : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.2 hco.symm
    rcases hε with h | h <;> rw [h]
    · simpa using h1
    · simpa using h1.neg_left
  have hbox := (unitProof_TRANSDIM unitProof_BIJ unitProof_POLYS n hn .S (φ 1) (even_realisation hn hD hφ unitProof_UNITD.2.1 1)).1
  have hnz : (n : ℤ) = M * d := by exact_mod_cast hd
  -- a signed coordinate that is not free
  have hcen : ∃ l s b, GA (lact (φ u)) (nu n) s b l = l ∧ ((s * ((j1 : ℤ) * ε) + b * (d : ℤ) : ℤ) : ZMod (2 * d)) ≠ 0 := by
    have dv : ∀ s b : ℤ, ((s * ((j1 : ℤ) * ε) + b * (d : ℤ) : ℤ) : ZMod (2 * d)) = 0 → 2 * (n : ℤ) ∣ s * j + (b * ε) * n := by
      intro s b h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      obtain ⟨c, hc⟩ := h
      push_cast at hc
      have hee : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
      have e2 : (j : ℤ) = M * j1 := by exact_mod_cast hj1
      refine ⟨c * ε, ?_⟩
      rw [e2, hnz]
      linear_combination (M : ℤ) * ε * hc - (M : ℤ) * j1 * s * hee
    unfold L85Cor2.Saturated at hsat
    push Not at hsat
    obtain ⟨s, i, hsi⟩ := hsat
    have e1 : lv1 (i, false) = ev n i.val := by simp [lv1, sgl]
    have e2 : lv1 (i, true) = -ev n i.val := by simp [lv1, sgl]
    by_cases h1 : spAct (φ (u ^ s)) (ev n i.val) = ev n i.val ∧ ¬ 2 * (n : ℤ) ∣ s * j
    · refine ⟨(i, false), s, 0, ?_, fun h0 => h1.2 ?_⟩
      · have h2 := h1.1
        rw [← e1, lv1_pow hφ] at h2
        have h3 := lv1_inj h2
        simp only [GA, zpow_zero, mul_one, zpow_natCast]; exact h3
      · have := dv s 0 h0; simpa using this
    · have h2 : spAct (φ (u ^ s)) (ev n i.val) = -ev n i.val ∧ ¬ 2 * (n : ℤ) ∣ s * j + n := hsi (fun h => by by_contra hc; exact h1 ⟨h, hc⟩)
      refine ⟨(i, false), s, 1, ?_, fun h0 => h2.2 ?_⟩
      · have h3 := h2.1
        rw [← e1, lv1_pow hφ, e1, ← e2] at h3
        have h4 := lv1_inj h3
        simp only [GA, zpow_one, zpow_natCast]
        rw [((nu_comm (φ u)).pow_left s).eq, Equiv.Perm.mul_apply, h4]; rfl
      · have h3 := dv s 1 h0
        rcases hε with h | h <;> rw [h] at h3
        · simpa using h3
        · obtain ⟨c, hc⟩ := h3
          exact ⟨c + 1, by linear_combination hc⟩
  have hcx := F16.CpfApi.cpf_isComplex cs χ
  have mcpf : ∀ s : Finset (Vec n × Vec n), s.image V ∈ cpf cs χ ↔ s ∈ cpfC n := by
    intro s
    rw [faces, Finset.mem_image]
    exact ⟨fun ⟨s', h1, h2⟩ => by rwa [← Finset.image_injective hinj h2], fun h => ⟨s, h, rfl⟩⟩
  have hdown : ∀ σ ∈ cpfC n, ∀ σ' ⊆ σ, σ' ∈ cpfC n := fun σ hσ σ' h => (mcpf _).1 (hcx.2 _ ((mcpf _).2 hσ) _ (Finset.image_subset_image h))
  have J := TD.modelD (T := TM n rev j (φ u)) (w := φ u) (j' := (j1 : ℤ) * ε) hn hg0 hd2 hd (by rw [hj']; exact mv_TM hn rev j (φ u)) hbox hdown hco' hcen
  obtain ⟨t, a, Ψ, h1, P⟩ := J.rows (fun F hF => by
    obtain ⟨l0, s, b, h2, h3⟩ := hcen
    have h4 : l0 ∉ F := fun h => h3 (hF l0 h s b h2)
    have h5 := Finset.card_lt_univ_of_notMem h4
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h5; omega)
  -- transfer to the library
  let Λ : CPFVtx (Fin n) → Finset (Vec n × Vec n) := fun v => (vbox n).filter fun p => V p = v
  have hvb : ∀ σ ∈ cpfC n, σ ⊆ vbox n := fun σ hσ => Finset.mem_powerset.1 (Finset.mem_filter.1 hσ).1
  have hU : ∀ σ ∈ cpfC n, (σ.image V).biUnion Λ = σ := by
    intro σ hσ
    ext p
    simp only [Λ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨q, hq, rfl⟩, _, h⟩; rw [hinj h]; exact hq
    · intro hp; exact ⟨V p, ⟨p, hp, rfl⟩, hvb σ hσ hp, rfl⟩
  have hex : ∀ s ∈ cpf cs χ, ∃ σ ∈ cpfC n, s = σ.image V := fun s hs => by
    rw [faces] at hs; obtain ⟨σ, h, rfl⟩ := Finset.mem_image.1 hs; exact ⟨σ, h, rfl⟩
  have tr : ∃ Ψ' : L85Punct.Arc (Fin (t + 1) × ZMod (2 * d)) → Finset (CPFVtx (Fin n)), Pack a (cpf cs χ) (fun s => s.image (fun v => (Rx χ)^[j] (act cs u v)) = s) Ψ' := by
    refine P.transfer Λ ?_ ?_ (fun s hs s' h => hcx.2 s hs s' h) ?_ ?_ ?_
    · intro s hs v hv
      obtain ⟨σ, hσ, rfl⟩ := hex s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨p, Finset.mem_filter.2 ⟨hvb σ hσ hp, rfl⟩⟩
    · intro s _ v _ s' _ v' _ p hp hp'
      exact (Finset.mem_filter.1 hp).2.symm.trans (Finset.mem_filter.1 hp').2
    · intro s hs
      obtain ⟨σ, hσ, rfl⟩ := hex s hs
      rw [hU σ hσ]; exact hσ
    · intro s hs
      obtain ⟨σ, hσ, rfl⟩ := hex s hs
      rw [hU σ hσ]
      have : (σ.image V).image (fun v => (Rx χ)^[j] (act cs u v)) = (σ.image (TM n rev j (φ u))).image V := by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun p hp => hT j u σ hσ p hp
      rw [this]; exact (Finset.image_injective hinj).eq_iff
    · intro σ hσ _
      exact ⟨σ.image V, (mcpf σ).2 hσ, (hU σ hσ).symm⟩
  obtain ⟨Ψ', P'⟩ := tr
  exact (P'.shell h1 (by omega)).1

end L85Row

/-! ### Type D: the half turn, and all rows -/

namespace L85Row

open F16 F18 HXL85CYC
open DNM1 DNM2 DNM4A DNM4B DNM5 DNM4AAux DNM1Aux DNM9
open private image_realisation liftVec lift_simple lift_neg representation_scaled from Library.StepsL1l.M074

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

namespace TDF

/-- the node of `B_(m+1)` under a node of `D_(m+2)` -/
def pi (m : ℕ) (i : Fin (m + 2)) : Fin (m + 1) := ⟨min i.val m, by omega⟩
/-- the exchange of the two end nodes -/
def sw (m : ℕ) : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩
noncomputable def scD (m : ℕ) (i : Fin (m + 2)) : ℝ := if i.val < m then 1 else Real.sqrt 2 / 2

theorem sw_val {m : ℕ} (i : Fin (m + 2)) : (sw m i).val = if i.val = m then m + 1 else if i.val = m + 1 then m else i.val := by
  unfold sw
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- two nodes are joined -/
def adj (m i j : ℕ) : Prop := (i + 1 = j ∧ j ≤ m) ∨ (j + 1 = i ∧ i ≤ m) ∨ (i + 1 = m ∧ j = m + 1) ∨ (j + 1 = m ∧ i = m + 1)
instance (m i j : ℕ) : Decidable (adj m i j) := by unfold adj; infer_instance

/-- the system of type `B_(m+1)` -/
abbrev WB (m : ℕ) : Type := (CoxeterMatrix.B (m + 1)).Group
def csB (m : ℕ) : CoxeterSystem (CoxeterMatrix.B (m + 1)) (WB m) := (CoxeterMatrix.B (m + 1)).toCoxeterSystem

/-- the system of type `A_(2m+1)` -/
abbrev WA (m : ℕ) : Type := (CoxeterMatrix.A (2 * m + 1)).Group
def csA (m : ℕ) : CoxeterSystem (CoxeterMatrix.A (2 * m + 1)) (WA m) := (CoxeterMatrix.A (2 * m + 1)).toCoxeterSystem
theorem finA (m : ℕ) : Finite (WA m) := FOLDB.finite_A (csA m)

open FOLDB in

theorem liftB {m : ℕ} (k : Fin (m + 1)) : ∃ u : WA m, ∀ v, pr m (F16.CoxeterSystem.geometricRepresentation (csA m) u v) =
    F16.CoxeterSystem.geometricRepresentation (csB m) ((csB m).simple k) (pr m v) := by
  by_cases hk : k.val = m
  · refine ⟨(csA m).simple (lo m k), fun v => ?_⟩
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, form_pr, sum_fib,
      ite_eq_left hk, map_sub, map_smul, pr_simple, fn_lo, smul_smul]
    congr 2; ring
  · refine ⟨(csA m).simple (lo m k) * (csA m).simple (hi m k), fun v => ?_⟩
    rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricRepresentation_simple_apply (csA m) (hi m k), F16.Glue.geometricRepresentation_simple_apply, form_pr,
      sum_fib, ite_eq_right hk]
    have h0 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A (2 * m + 1)) (simpleRoot (lo m k)) (simpleRoot (hi m k)) = 0 := by
      have q1 : (lo m k).val = k.val := rfl
      have q2 : (hi m k).val = 2 * m - k.val := rfl
      have := k.isLt
      rw [formA, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [map_sub, map_smul, h0, smul_eq_mul, mul_zero, sub_zero, pr_simple, fn_lo, fn_hi, smul_smul]
    rw [sub_sub, ← add_smul]
    congr 2; ring

/-- the longest element in signed coordinates -/
def zD (m : ℕ) : SPerm (m + 2) := (1, fun j => decide (m % 2 = 0 ∨ j.val ≠ m + 1))

theorem zD_even (m : ℕ) : IsEven (zD m) := by
  unfold IsEven zD
  by_cases h : m % 2 = 0
  · have : (Finset.univ.filter fun j : Fin (m + 2) => decide (m % 2 = 0 ∨ j.val ≠ m + 1) = true) = Finset.univ := by ext j; simp [h]
    rw [this, Finset.card_univ, Fintype.card_fin]; omega
  · have : (Finset.univ.filter fun j : Fin (m + 2) => decide (m % 2 = 0 ∨ j.val ≠ m + 1) = true) = Finset.univ.erase ⟨m + 1, by omega⟩ := by
      ext j; simp [h, Fin.ext_iff]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega

/-- the opposition on the nodes -/
def opD (m : ℕ) (i : Fin (m + 2)) : Fin (m + 2) := if m % 2 = 0 then i else sw m i

theorem zD_alpha {m : ℕ} (i : Fin (m + 2)) : spAct (zD m) (alpha (m + 2) i.val) = -alpha (m + 2) (opD m i).val := by
  funext j
  change (if decide (m % 2 = 0 ∨ j.val ≠ m + 1) = true then (-1 : ℤ) else 1) * alpha (m + 2) i.val j = -alpha (m + 2) (opD m i).val j
  have hi := i.isLt; have hj := j.isLt
  unfold opD
  by_cases h : m % 2 = 0
  · simp [h]
  · simp only [h, false_or, ite_false, sw_val, decide_eq_true_eq]
    unfold alpha
    split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, ev] <;> split_ifs <;> omega

variable {m : ℕ} {W : Type} [Group W] [Finite W] {M : CoxeterMatrix (Fin (m + 2))} {cs : CoxeterSystem M W} (hm : 2 ≤ m) (hD : IsTypeD (m + 2) M) (χ : Bicolouring cs)

include hD in
theorem entD (i j : Fin (m + 2)) : M i j = if i.val = j.val then 1 else if adj m i.val j.val then 3 else 2 := by
  have h := hD i j
  change M i j = _ at h
  rw [h]; unfold dM adj
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | omega

include hD in
theorem formD (i j : Fin (m + 2)) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = if i.val = j.val then 1 else if adj m i.val j.val then -(1 / 2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, entD hD]
  split_ifs
  · simp
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]
  · simp

theorem fibD (i j : Fin (m + 2)) : pi m j = pi m i ↔ (j = i ∨ j = sw m i) := by
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, sw_val]; simp only [pi]
  have := i.isLt; have := j.isLt
  split_ifs <;> omega

theorem sumD (g : Fin (m + 2) → ℝ) (k : Fin (m + 1)) : ∑ i ∈ Finset.univ.filter (fun i => pi m i = k), g i =
    if k.val < m then g ⟨k.val, by omega⟩ else g ⟨m, by omega⟩ + g ⟨m + 1, by omega⟩ := by
  have hk := k.isLt
  split_ifs with h
  · have : Finset.univ.filter (fun i => pi m i = k) = {⟨k.val, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, pi]; omega
    rw [this, Finset.sum_singleton]
  · have : Finset.univ.filter (fun i => pi m i = k) = {⟨m, by omega⟩, ⟨m + 1, by omega⟩} := by
      ext i; have := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pi]; omega
    rw [this, Finset.sum_pair (by simp [Fin.ext_iff])]

include hm hD in
theorem gramD (k : Fin (m + 1)) (j : Fin (m + 2)) : scD m j * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.B (m + 1)) (simpleRoot k) (simpleRoot (pi m j)) =
    ∑ i ∈ Finset.univ.filter (fun i => pi m i = k), scD m i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hk := k.isLt; have hj := j.isLt
  rw [sumD, FOLDB.formB]
  simp only [formD hD, scD, pi, adj, lt_self_iff_false, ite_false]
  by_cases h1 : k.val < m
  · simp only [h1, ite_true]
    by_cases h2 : j.val < m
    · have e : min j.val m = j.val := by omega
      simp only [h2, e, ite_true]
      split_ifs <;> first | omega | rfl
    · have e : min j.val m = m := by omega
      simp only [h2, e, or_true, true_or, and_true, true_and, le_refl, ite_true, ite_false]
      split_ifs <;> first | omega | (simp only [mul_neg, mul_zero, one_mul]; try nlinarith)
  · have e1 : k.val = m := by omega
    have e2 : ¬ m + 1 < m := by omega
    have e3 : ¬ m < m := by omega
    simp only [e1, e2, e3, or_true, true_or, and_true, true_and, le_refl, ite_true, ite_false]
    by_cases h2 : j.val < m
    · have e : min j.val m = j.val := by omega
      simp only [h2, e, or_true, true_or, and_true, true_and, le_refl, ite_true, ite_false]
      split_ifs <;> first | omega | (simp; done) | (simp only [one_mul, mul_neg, mul_one, mul_zero, add_zero]; ring)
    · have e : min j.val m = m := by omega
      simp only [h2, e, or_true, true_or, and_true, true_and, le_refl, ite_true, ite_false]
      rcases (show j.val = m ∨ j.val = m + 1 by omega) with h3 | h3 <;> simp only [h3, or_true, true_or, and_true, true_and, le_refl, ite_true, ite_false] <;> split_ifs <;> first | omega | (simp; done) | ring

include hm hD in
/-- the colours of `B_(m+1)` -/
theorem colD (i : Fin (m + 2)) : χ.colour (sw m i) = χ.colour i := by
  -- both end nodes are joined to the node `m - 1`
  have ne : ∀ a b : Fin (m + 2), adj m a.val b.val → χ.colour a ≠ χ.colour b := by
    intro a b hab h
    have hne : a ≠ b := by rintro rfl; unfold adj at hab; omega
    have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne h
    rw [formD hD, ite_eq_right (fun e => hne (Fin.ext e)), ite_eq_left hab] at h0
    norm_num at h0
  have hm1 : m - 1 + 1 = m := by omega
  have e1 := ne ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (Or.inl ⟨hm1, le_rfl⟩)
  have e2 := ne ⟨m - 1, by omega⟩ ⟨m + 1, by omega⟩ (Or.inr (Or.inr (Or.inl ⟨hm1, rfl⟩)))
  have e3 : χ.colour ⟨m, by omega⟩ = χ.colour ⟨m + 1, by omega⟩ := by
    revert e1 e2; cases χ.colour ⟨m - 1, by omega⟩ <;> cases χ.colour ⟨m, by omega⟩ <;> cases χ.colour ⟨m + 1, by omega⟩ <;> simp
  unfold sw
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact e3.symm
  · rw [h2]; exact e3
  · rfl

include hm hD in
/-- its colours -/
def chiB : Bicolouring (csB m) where
  colour k := χ.colour ⟨k.val, by omega⟩
  comm i j h := by
    by_cases hij : i = j
    · rw [hij]
    · have hM : CoxeterMatrix.B (m + 1) i j = 2 := by
        by_contra hc
        have hadj : adj m i.val j.val := by
          have h1 := FOLDB.entryB (m + 1) i j
          rw [ite_eq_right hij] at h1
          have hi := i.isLt; have hj := j.isLt
          unfold adj
          by_contra h2
          apply hc; rw [h1, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hne : (⟨i.val, by omega⟩ : Fin (m + 2)) ≠ ⟨j.val, by omega⟩ := fun e => hij (Fin.ext (Fin.mk.inj e))
        have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne h
        rw [formD hD, ite_eq_right (fun e => hij (Fin.ext e)), ite_eq_left hadj] at h0
        norm_num at h0
      exact F18.OptApi.simple_commute_of_two (csB m) hM

include hm hD χ in
theorem finB : Finite (WB m) := by
  have := finA m
  exact finite_below (csB m) ⟨Fin (2 * m + 1), CoxeterMatrix.A (2 * m + 1), WA m, csA m, FOLDB.up (csA m) (chiB hm hD χ), DICTA.path_irreducible (by omega)⟩ (FOLDB.pr m) FOLDB.pr_surj (fun k => liftB k)

@[reducible] def QD : CoxFactor := ⟨Fin (m + 2), M, W, cs, χ, DNM9VEC.irr_D (by omega) hD⟩
@[reducible] noncomputable def QBD : CoxFactor := @CoxFactor.mk (Fin (m + 1)) inferInstance inferInstance (CoxeterMatrix.B (m + 1)) (WB m) inferInstance (finB hm hD χ) (csB m) (chiB hm hD χ) (FOLDB.irrB m)

/-- **`D_(m+2)` folds to `B_(m+1)`** -/
noncomputable def foldD : Fold0 (QD hm hD χ) (QBD hm hD χ) where
  δ := sw m
  π := pi m
  sc := scD m
  col := ⟨fun i j => by
    change M (sw m i) (sw m j) = M i j
    rw [entD hD, entD hD, sw_val, sw_val]; unfold adj
    have := i.isLt; have := j.isLt
    split_ifs <;> first | rfl | omega, fun i => colD hm hD χ i⟩
  inv := fun i => Equiv.swap_apply_self _ _ i
  orth := fun i h => by
    change M i (sw m i) = 2
    have h1 : (sw m i).val ≠ i.val := fun e => h (Fin.ext e)
    rw [entD hD, ite_eq_right (Ne.symm h1), ite_eq_right]
    rw [sw_val] at h1 ⊢; unfold adj
    split_ifs at h1 ⊢ <;> omega
  fib := fun i j => fibD i j
  surj := fun k => ⟨⟨k.val, by omega⟩, by ext; simp only [pi]; omega⟩
  colr := fun i => by
    change χ.colour ⟨min i.val m, _⟩ = χ.colour i
    have hi := i.isLt
    by_cases h : i.val ≤ m
    · congr 1; ext; simp only; omega
    · have h1 := colD hm hD χ i
      rw [← h1]; congr 1; ext; rw [sw_val]; simp only; split_ifs <;> omega
  scpos := fun i => by change 0 < scD m i; unfold scD; split_ifs <;> positivity
  scd := fun i => by
    change scD m (sw m i) = scD m i
    unfold scD
    have : (sw m i).val < m ↔ i.val < m := by rw [sw_val]; split_ifs <;> omega
    simp only [this]
  gram := fun k j => by convert gramD hm hD k j

include hm hD in
theorem orderD : χ.order = 2 * m + 2 := by
  have := finA m
  have := finB hm hD χ
  have h := (foldD hm hD χ).order_eq
  change (chiB hm hD χ).order = χ.order at h
  rw [← h]; exact FOLDB.order_B (csA m) _

theorem oppD : HXRF.U01Aux.oppPerm (QD hm hD χ) = 1 ∨ HXRF.U01Aux.oppPerm (QD hm hD χ) = sw m := by
  have hn : 4 ≤ m + 2 := by omega
  obtain ⟨φ, hφ, _⟩ := unitProof_UNITD.2.1 (m + 2) hn W M cs hD
  obtain ⟨w, hw⟩ := ((image_realisation hn hD hφ unitProof_UNITD.2.1).2 (zD m)).1 (zD_even m)
  have hact : ∀ i : Fin (m + 2), rp (QD hm hD χ) w (simpleRoot i) = -simpleRoot (opD m i) := by
    intro i
    have h := representation_scaled hn hD hφ unitProof_UNITD.2.2 w 1 (alpha (m + 2) i.val)
    rw [one_smul, one_smul, lift_simple hn, hw, zD_alpha] at h
    refine h.trans ?_
    rw [lift_neg hn, lift_simple hn]
  have hlong := HXRF.U16Aux.longest_of_negative_simples (QD hm hD χ) w fun i => ⟨opD m i, hact i⟩
  have hopp : ∀ i : Fin (m + 2), HXRF.U01Aux.oppPerm (QD hm hD χ) i = opD m i := by
    intro i
    have h := HXRF.U01Aux.longest_simpleRoot16 (QD hm hD χ) i
    rw [← hlong] at h
    have h2 := (hact i).symm.trans h
    exact (Finsupp.single_left_injective one_ne_zero (neg_injective h2)).symm
  by_cases h : m % 2 = 0
  · left; exact Equiv.ext fun i => (hopp i).trans (by unfold opD; rw [ite_eq_left h]; rfl)
  · right; exact Equiv.ext fun i => (hopp i).trans (by unfold opD; rw [ite_eq_right h])

end TDF

open TDF in

theorem rowsD {n : ℕ} (hn : 4 ≤ n) {W : Type} [Group W] [Finite W] {M : CoxeterMatrix (Fin n)} {cs : CoxeterSystem M W} (hD : IsTypeD n M) (χ : Bicolouring cs) (j : ℕ) (u : W) :
    SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  by_cases hnj : n ∣ j
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : 2 ≤ m := by omega
    refine half_all (QD hm hD χ) (fun _ => ?_) j ?_ u
    · rcases oppD hm hD χ with h | h
      · exact .inl h
      · exact .inr ⟨QBD hm hD χ, (foldD hm hD χ).up, h.symm⟩
    · change χ.order + 2 ∣ 2 * j
      rw [orderD hm hD χ]
      obtain ⟨c, rfl⟩ := hnj
      exact ⟨c, by ring⟩
  · obtain ⟨φ, hφ, _⟩ := unitProof_UNITD.2.1 n hn W M cs hD
    exact rowsD_ndvd hn hD χ hφ j hnj u

end L85Row

/-! ### Relabelling of the nodes, and the joint theorem over the classification -/

namespace L85Row

open F1 F16 F18 UCore RELABELAux HXL85CYC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section re
variable {B B' W : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : B ≃ B')

include hirr in
theorem rx_mem (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) : Rx χ v ∈ verts (cpf cs χ) := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  have h := (RP Q ⟨v, hv⟩).2
  rw [RP_val] at h; exact h

include hirr in
theorem rx_re (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) : Rx (reindexCol χ e) (tV e v) = tV e (Rx χ v) := by
  have hz' : tV e v ∈ verts (cpf (cs.reindex e) (reindexCol χ e)) := (tV_mem_verts cs χ e v).mpr hv
  rw [(F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs hirr χ) v hv).1,
    (F44.RLift.rlift (cs.reindex e) (reindexCol χ e) (F44.OptApi.levelsL1_at (cs.reindex e) (UCore.irr_reindex M e hirr) (reindexCol χ e)) (tV e v) hz').1]
  have hc : ((∃ i, (reindexCol χ e).colour i = false ∧ (tV e v).root = simpleRoot i) ∨ ∃ i, (reindexCol χ e).colour i = true ∧ (tV e v).root = -simpleRoot i) ↔
      ((∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i) :=
    or_congr (ex_tE (col_tE χ e false) fun i => tE_eq_simpleRoot e v.root i) (ex_tE (col_tE χ e true) fun i => tE_eq_neg_simpleRoot e v.root i)
  simp only [hc]
  simp only [tV, rphi_tE]
  split_ifs
  · rw [map_neg]
  · rfl

include hirr in
theorem rxj_re (j : ℕ) (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) : (Rx (reindexCol χ e))^[j] (tV e v) = tV e ((Rx χ)^[j] v) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rx_re cs hirr χ e v hv, ih _ (rx_mem cs hirr χ v hv)]

theorem act_re (u : W) (v : CPFVtx B) : act (cs.reindex e) u (tV e v) = tV e (act cs u v) := congrArg (CPFVtx.mk (tE e v.root)) (rep_tE cs e u v.pt)

theorem act_mem (u : W) (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) : act cs u v ∈ verts (cpf cs χ) :=
  Finset.mem_coe.mp ((F18.OptApi.isSimpAut_act cs χ u).1.mapsTo (Finset.mem_coe.mpr hv))

/-- the inverse of the vertex map -/
noncomputable def tVi (e : B ≃ B') (v' : CPFVtx B') : CPFVtx B := ⟨(tE e).symm v'.root, (tE e).symm v'.pt⟩

include hirr in
/-- **a row does not depend on the names of the nodes** -/
theorem row_reindex (j : ℕ) (u : W) (h : SHL.Shellable (orbitC (cpf (cs.reindex e) (reindexCol χ e)) fun v => (Rx (reindexCol χ e))^[j] (act (cs.reindex e) u v))) :
    SHL.Shellable (orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)) := by
  classical
  have hb : ∀ s : Finset (CPFVtx B'), s.biUnion (fun v => {tVi e v}) = s.image (tVi e) := fun s => Finset.biUnion_singleton
  have hr : ∀ v, tV e (tVi e v) = v := tV_surj e
  have hl : ∀ v, tVi e (tV e v) = v := fun v => tV_inj e (hr _)
  have hi1 : ∀ s : Finset (CPFVtx B'), (s.image (tVi e)).image (tV e) = s := fun s => by
    rw [Finset.image_image, show tV e ∘ tVi e = id from funext hr, Finset.image_id]
  have hi2 : ∀ s : Finset (CPFVtx B), (s.image (tV e)).image (tVi e) = s := fun s => by
    rw [Finset.image_image, show tVi e ∘ tV e = id from funext hl, Finset.image_id]
  have hC := F44.Bridge.cpf_isComplex cs χ
  have hC' := F44.Bridge.cpf_isComplex (cs.reindex e) (reindexCol χ e)
  have hf : ∀ s, s ∈ cpf (cs.reindex e) (reindexCol χ e) → s.image (tVi e) ∈ cpf cs χ := fun s hs => (image_tV_mem_cpf cs χ e _).1 (by rw [hi1]; exact hs)
  refine orbit_transfer (T' := fun v => (Rx (reindexCol χ e))^[j] (act (cs.reindex e) u v)) (fun v => {tVi e v}) (fun _ _ v _ => Finset.singleton_nonempty _) ?_ (fun s hs s' h => hC'.2 _ hs _ h) ?_ ?_ (fun s hs s' h => hC.2 _ hs _ h) ?_ h
  · intro s _ v _ s' _ v' _ p hp hp'
    rw [Finset.mem_singleton] at hp hp'
    rw [← hr v, ← hr v', ← hp, ← hp']
  · intro s hs; rw [hb]; exact hf s hs
  · intro s hs
    rw [hb]
    have hcom : s.image (fun v => (Rx (reindexCol χ e))^[j] (act (cs.reindex e) u v)) = ((s.image (tVi e)).image fun v => (Rx χ)^[j] (act cs u v)).image (tV e) := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun v hv => ?_
      have hv' : tVi e v ∈ verts (cpf cs χ) := (F18.OptApi.mem_verts_iff_singleton _ _).2 (hC.2 _ (hf s hs) _ (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hv))))
      change _ = tV e ((Rx χ)^[j] (act cs u (tVi e v)))
      rw [← rxj_re cs hirr χ e j _ (act_mem cs χ u _ hv'), ← act_re, hr]
    rw [hcom]
    constructor
    · intro h; conv_rhs => rw [← h, hi2]
    · intro h; rw [h, hi1]
  · intro σ hσ _
    exact ⟨σ.image (tV e), (image_tV_mem_cpf cs χ e σ).2 hσ, by rw [hb, hi2]⟩
end re

/-- the rows that are not proved here: `E_7` at `j ≡ 5 (mod 10)`, `H_4` at `j ≡ 8 (mod 16)`, `E_8` at `j ≡ 4, 8, 12 (mod 16)` -/
def Left (T : TypeName) (j : ℕ) : Prop := match T with
  | .E7 => j % 10 = 5
  | .H4 => j % 16 = 8
  | .E8 => j % 4 = 0 ∧ j % 16 ≠ 0
  | _ => False

/-- `rot_types`. Every row
`Rot(j, u)` of `Q` is shellable, if `(T, j)` is not one of the rows of `Left`. -/
theorem rot_of_type (Q : CoxFactor) (T : TypeName) (e : Q.B ≃ Fin T.rank) (hv : T.Valid) (hE : HasEntries T (CoxeterMatrix.reindex e Q.M)) (j : ℕ) (hj : ¬ Left T j) (u : Q.G) :
    SHL.Shellable (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[j] (act Q.cs u v)) := by
  refine row_reindex Q.cs Q.irr Q.chi e j u ?_
  have key : ∀ (n : ℕ) (N M' : CoxeterMatrix (Fin n)) (c : CoxeterSystem M' Q.G) (χ : Bicolouring c), (∀ a b, M'.M a b = N a b) →
      (∀ (c : CoxeterSystem N Q.G) (χ : Bicolouring c), SHL.Shellable (orbitC (cpf c χ) fun v => (Rx χ)^[j] (act c u v))) →
      SHL.Shellable (orbitC (cpf c χ) fun v => (Rx χ)^[j] (act c u v)) := by
    intro n N M' c χ h H
    obtain rfl : M' = N := by
      cases M'; cases N; congr 1; ext a b; exact h a b
    exact H c χ
  cases T with
  | A n => exact key _ _ _ _ _ hE fun c χ => rowsA hv χ j u
  | B n =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 2 ≤ n := hv; omega⟩
    exact key _ _ _ _ _ hE fun c χ => rowsB χ j u
  | D n => exact rowsD hv (fun a b => hE a b) _ j u
  | I2 k =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by have : 3 ≤ k := hv; omega⟩
    refine key _ (CoxeterMatrix.I (m + 1)) _ _ _ (fun a b => (hE a b).trans ?_) fun c χ => rowsI2 (by omega) χ j u
    change (if a = b then 1 else m + 3) = CoxeterMatrix.I (m + 1) a b
    fin_cases a <;> fin_cases b <;> rfl
  | E6 => exact key _ _ _ _ _ hE fun c χ => rowsE6 χ j u
  | E7 => exact key _ _ _ _ _ hE fun c χ => rowsE7 χ j hj u
  | E8 => exact key _ _ _ _ _ hE fun c χ => rowsE8 χ j (by change ¬ (j % 4 = 0 ∧ j % 16 ≠ 0) at hj; omega) u
  | F4 => exact key _ _ _ _ _ hE fun c χ => rowsF4 χ j u
  | H3 => exact key _ _ _ _ _ hE fun c χ => rowsH3 χ j u
  | H4 => exact key _ _ _ _ _ hE fun c χ => rowsH4 χ j hj u

/-- every finite irreducible Coxeter system has a type -/
theorem rot_types (Q : CoxFactor) : ∃ (T : TypeName) (e : Q.B ≃ Fin T.rank), T.Valid ∧ HasEntries T (CoxeterMatrix.reindex e Q.M) :=
  CLASSNC.unitProof_CLASSNC Q.B Q.G Q.M Q.cs Q.irr

end L85Row

namespace L85Row

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem rowB : L85RowB.UNIT_L85ROWB := by
  refine ⟨fun Q T e hv hE j u hj => ?_, fun Q => rot_types Q, fun t a e ha he => ?_⟩
  swap
  · have ho : ∀ c : L85Punct.Arc (Fin (t + 1) × ZMod e), L85RowB.CutNoLast c ↔ Ok t e c := fun c => by cases c <;> exact Iff.rfl
    have h := interval a e ha he
    simp only [InY, ← ho] at h
    exact h
  have h1 : SHL.Shellable (L85Cyc.Rot Q j u) := rot_of_type Q T e hv hE j (fun h => hj (by cases T <;> exact h)) u
  exact ⟨h1, HXSHCMAux.shellable_cm _ _ h1⟩

end L85Row

theorem L85RowB.unitProof_L85ROWB : L85RowB.UNIT_L85ROWB := L85Row.rowB
