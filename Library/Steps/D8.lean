/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D8

open F26

open Classical in
/--
`i` joined to `j` iff `i ≠ j` and `m_ij ≠ 2`) with an even number of nodes (`Even (Fintype.card B)`): for every automorphism `κ`
of `Y` (a permutation of the nodes keeping every label `m_ij`) with `κ² = 1`, and every `σ` with values `1` or `-1` on the
`κ`-fixed nodes and `σ(x) = -σ(y)` for joined `κ`-fixed nodes `x, y` (`σ` is given on all nodes; it is `0` otherwise. -/
def UNIT_D8 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → Even (Fintype.card B) →
    ∀ κ : Equiv.Perm B, (∀ i j : B, M (κ i) (κ j) = M i j) → κ * κ = 1 →
    ∀ σ : B → ℤ, (∀ x : B, κ x = x → σ x = 1 ∨ σ x = -1) →
    (∀ x y : B, κ x = x → κ y = y → (coxeterGraph M).Adj x y → σ x = -σ y) →
    -- the exception: `κ = 1`, a branch node `b` with three arms, each with an odd number of nodes
    (∀ b : B, κ = 1 → D1.IsBranch M b → Nat.card (D1.Arm M b) = 3 → (∀ A : D1.Arm M b, Odd A.supp.ncard) →
      ∑ x ∈ Finset.univ.filter (fun x => κ x = x), σ x = -2 * σ b) ∧
    -- otherwise the sum is `0`
    (¬ (κ = 1 ∧ ∃ b : B, D1.IsBranch M b ∧ Nat.card (D1.Arm M b) = 3 ∧ ∀ A : D1.Arm M b, Odd A.supp.ncard) →
      ∑ x ∈ Finset.univ.filter (fun x => κ x = x), σ x = 0)

end D8

namespace D8Aux

open SimpleGraph

theorem path_sum_aux : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n + 1 →
    G.Preconnected →
    (∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ b = c ∨ a = c) →
    ∀ (σ : V → ℤ), (∀ x, σ x = 1 ∨ σ x = -1) → (∀ x y, G.Adj x y → σ x = -σ y) →
    ∀ ℓ : V, (∀ a b, G.Adj ℓ a → G.Adj ℓ b → a = b) → ((∑ x, σ x = 0) ∨ ∑ x, σ x = σ ℓ) := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard _ _ σ _ _ ℓ _
    right
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Finset.sum_eq_single ℓ (fun x _ hx => absurd (Subsingleton.elim x ℓ) hx) (by simp)
  | succ n ih =>
    intro V _ G hcard hc hd σ hσ halt ℓ hl
    classical
    obtain ⟨v, hv⟩ : ∃ v, v ≠ ℓ := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨p⟩ := hc ℓ v
    have hnn : ¬ p.Nil := fun hn => hv hn.eq.symm
    have hadj : G.Adj ℓ p.snd := p.adj_snd hnn
    have hu : p.snd ≠ ℓ := hadj.ne.symm
    have hs : ∀ w ∉ {x : V | x ≠ ℓ}, (G.neighborSet w).Subsingleton := by
      intro w hw
      have hwl : w = ℓ := by simpa using hw
      subst hwl
      intro a ha b hb
      exact hl a b ha hb
    have hc' : (G.induce {x : V | x ≠ ℓ}).Preconnected := hc.induce_of_degree_eq_one hs
    have hcard' : Fintype.card ↥{x : V | x ≠ ℓ} = n + 1 := by
      have h1 : Fintype.card {x : V // x ≠ ℓ} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have h2 : Fintype.card ↥{x : V | x ≠ ℓ} = Fintype.card {x : V // x ≠ ℓ} := by
        exact Fintype.card_congr (Equiv.refl _)
      omega
    have hd' : ∀ (v : ↥{x : V | x ≠ ℓ}) a b c, (G.induce {x : V | x ≠ ℓ}).Adj v a →
        (G.induce {x : V | x ≠ ℓ}).Adj v b → (G.induce {x : V | x ≠ ℓ}).Adj v c →
        a = b ∨ b = c ∨ a = c := by
      intro v a b c ha hb hc3
      have := hd v.1 a.1 b.1 c.1 ha hb hc3
      simpa [Subtype.ext_iff] using this
    have hl' : ∀ a b : ↥{x : V | x ≠ ℓ}, (G.induce {x : V | x ≠ ℓ}).Adj ⟨p.snd, hu⟩ a →
        (G.induce {x : V | x ≠ ℓ}).Adj ⟨p.snd, hu⟩ b → a = b := by
      intro a b ha hb
      have ha' : G.Adj p.snd a.1 := ha
      have hb' : G.Adj p.snd b.1 := hb
      have := hd p.snd ℓ a.1 b.1 hadj.symm ha' hb'
      rcases this with h | h | h
      · exact absurd h.symm a.2
      · exact Subtype.ext h
      · exact absurd h.symm b.2
    have ih' := ih ↥{x : V | x ≠ ℓ} (G.induce {x : V | x ≠ ℓ}) hcard' hc' hd' (fun x => σ x.1)
      (fun x => hσ x.1) (fun x y hxy => halt x.1 y.1 hxy) ⟨p.snd, hu⟩ hl'
    have hsum : ∑ x, σ x = σ ℓ + ∑ x : {x : V // x ≠ ℓ}, σ x.1 := Fintype.sum_eq_add_sum_subtype_ne σ ℓ
    have hsum' : ∑ x : ↥{x : V | x ≠ ℓ}, σ x.1 = ∑ x : {x : V // x ≠ ℓ}, σ x.1 := rfl
    have hneg : σ ℓ = -σ p.snd := halt ℓ p.snd hadj
    rcases ih' with h | h
    · right; rw [hsum, ← hsum', h]; simp
    · left; rw [hsum, ← hsum', h]; simp [hneg]

theorem path_sum {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (hd : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ b = c ∨ a = c)
    (σ : V → ℤ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1) (halt : ∀ x y, G.Adj x y → σ x = -σ y)
    (ℓ : V) (hl : ∀ a b, G.Adj ℓ a → G.Adj ℓ b → a = b) :
    (∑ x, σ x = 0) ∨ ∑ x, σ x = σ ℓ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨ℓ⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  exact path_sum_aux n V G hn hc hd σ hσ halt ℓ hl

/-- the sum of `±1` labels has the parity of the number of terms -/
theorem sum_odd_iff {V : Type} [Fintype V] (σ : V → ℤ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1) :
    Even (∑ x, σ x) ↔ Even (Fintype.card V) := by
  have h : ∀ x, 2 ∣ σ x + 1 := by
    intro x; rcases hσ x with h | h <;> rw [h] <;> norm_num
  have h2 : (2 : ℤ) ∣ ∑ x, (σ x + 1) := Finset.dvd_sum (fun x _ => h x)
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  have h3 : Even (∑ x, σ x + (Fintype.card V : ℤ)) := even_iff_two_dvd.mpr h2
  rw [Int.even_add, Int.even_natCast] at h3
  exact h3

/-- the corollary: an even number of nodes gives sum zero -/
theorem path_sum_even {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (hd : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ b = c ∨ a = c)
    (σ : V → ℤ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1) (halt : ∀ x y, G.Adj x y → σ x = -σ y)
    (ℓ : V) (hl : ∀ a b, G.Adj ℓ a → G.Adj ℓ b → a = b) (hev : Even (Fintype.card V)) :
    ∑ x, σ x = 0 := by
  rcases path_sum G hc hd σ hσ halt ℓ hl with h | h
  · exact h
  · exfalso
    have h1 := (sum_odd_iff σ hσ).mpr hev
    rw [h] at h1
    rcases hσ ℓ with h2 | h2 <;> rw [h2] at h1 <;> revert h1 <;> decide

/-- odd number of nodes: the sum is `σ ℓ` -/
theorem path_sum_odd {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (hd : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ b = c ∨ a = c)
    (σ : V → ℤ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1) (halt : ∀ x y, G.Adj x y → σ x = -σ y)
    (ℓ : V) (hl : ∀ a b, G.Adj ℓ a → G.Adj ℓ b → a = b) (hod : ¬ Even (Fintype.card V)) :
    ∑ x, σ x = σ ℓ := by
  rcases path_sum G hc hd σ hσ halt ℓ hl with h | h
  · exfalso
    have h1 := (sum_odd_iff σ hσ).mp (by rw [h]; exact ⟨0, rfl⟩)
    exact hod h1
  · exact h

end D8Aux

namespace D8Aux

open F26 SimpleGraph

theorem branch_of_three {B : Type} [Fintype B] (M : CoxeterMatrix B) {v a b c : B}
    (ha : (coxeterGraph M).Adj v a) (hb : (coxeterGraph M).Adj v b) (hc : (coxeterGraph M).Adj v c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : D1.IsBranch M v := by
  unfold D1.IsBranch
  have hsub : ({a, b, c} : Set B) ⊆ (coxeterGraph M).neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h3 : ({a, b, c} : Set B).ncard = 3 := Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← h3]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

theorem le_two {B : Type} [Fintype B] (M : CoxeterMatrix B) {v : B} (hv : ¬ D1.IsBranch M v) :
    ∀ a b c, (coxeterGraph M).Adj v a → (coxeterGraph M).Adj v b → (coxeterGraph M).Adj v c →
      a = b ∨ b = c ∨ a = c := by
  intro a b c ha hb hc
  by_contra h
  push Not at h
  exact hv (branch_of_three M ha hb hc h.1 h.2.1 h.2.2)

theorem adj_perm {B : Type} [Fintype B] (M : CoxeterMatrix B) (κ : Equiv.Perm B)
    (hκ : ∀ i j : B, M (κ i) (κ j) = M i j) (x y : B) :
    (coxeterGraph M).Adj (κ x) (κ y) ↔ (coxeterGraph M).Adj x y := by
  rw [D1Aux.adj_iff, D1Aux.adj_iff, hκ x y]
  simp

open Classical in
theorem fixed_even {B : Type} [Fintype B] (κ : Equiv.Perm B) (hk : κ * κ = 1)
    (hev : Even (Fintype.card B)) :
    Even (Finset.univ.filter (fun x => κ x = x)).card := by
  have hσ : κ ^ 2 ^ 1 = 1 := by simpa [pow_two] using hk
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Equiv.Perm.card_compl_support_modEq (p := 2) (n := 1) hσ
  have hfe : Finset.univ.filter (fun x => κ x = x) = (Equiv.Perm.support κ)ᶜ := by
    ext x; simp [Equiv.Perm.mem_support]
  rw [hfe]
  rw [Nat.even_iff] at hev ⊢
  unfold Nat.ModEq at h
  omega

end D8Aux

namespace D8Aux

open F26 SimpleGraph

open Classical in
theorem fixed_preconn {B : Type} [Fintype B] (M : CoxeterMatrix B)
    (hconn : (coxeterGraph M).Connected) (hacyc : (coxeterGraph M).IsAcyclic)
    (κ : Equiv.Perm B) (hκ : ∀ i j : B, M (κ i) (κ j) = M i j) :
    ((coxeterGraph M).induce {x : B | κ x = x}).Preconnected := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : κ x = x := hx
  have hy' : κ y = y := hy
  obtain ⟨p, hp⟩ := (hconn.preconnected x y).exists_isPath
  let f : (coxeterGraph M) →g (coxeterGraph M) := ⟨κ, fun {a b} h => (adj_perm M κ hκ a b).mpr h⟩
  have hq : (p.map f).IsPath := hp.map κ.injective
  have hq' : ((p.map f).copy hx' hy').IsPath := by simpa using hq
  have hsub := hacyc.subsingleton_path x y
  have heq : (p.map f).copy hx' hy' = p := by
    have := hsub.elim (⟨(p.map f).copy hx' hy', hq'⟩ : (coxeterGraph M).Path x y) ⟨p, hp⟩
    exact congrArg Subtype.val this
  have hsupp : p.support.map κ = p.support := by
    have := congrArg SimpleGraph.Walk.support heq
    simpa [SimpleGraph.Walk.support_map, f] using this
  have hall : ∀ v ∈ p.support, v ∈ {x : B | κ x = x} := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := congrArg (fun l => l[i]?) hsupp
    have h2 : κ p.support[i] = p.support[i] := by
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi] using this
    exact h2
  exact ⟨p.induce {x : B | κ x = x} hall⟩

open Classical in
theorem kappa_ne_one {B : Type} [Fintype B] (M : CoxeterMatrix B)
    (hconn : (coxeterGraph M).Connected) (hacyc : (coxeterGraph M).IsAcyclic)
    (huniq : ∀ b c : B, D1.IsBranch M b → D1.IsBranch M c → b = c)
    (hdeg : ∀ b : B, D1.IsBranch M b → ((coxeterGraph M).neighborSet b).ncard = 3)
    (hev : Even (Fintype.card B))
    (κ : Equiv.Perm B) (hκ : ∀ i j : B, M (κ i) (κ j) = M i j) (hk : κ * κ = 1) (hne : κ ≠ 1)
    (σ : B → ℤ) (hσ : ∀ x : B, κ x = x → σ x = 1 ∨ σ x = -1)
    (halt : ∀ x y : B, κ x = x → κ y = y → (coxeterGraph M).Adj x y → σ x = -σ y) :
    ∑ x ∈ Finset.univ.filter (fun x => κ x = x), σ x = 0 := by
  by_cases hF : ∃ x, κ x = x
  swap
  · push Not at hF
    have : Finset.univ.filter (fun x => κ x = x) = ∅ := by ext x; simp [hF x]
    rw [this]; simp
  obtain ⟨x0, hx0⟩ := hF
  obtain ⟨y0, hy0⟩ : ∃ y, κ y ≠ y := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext (fun x => by simpa using h x))
  have hpre := fixed_preconn M hconn hacyc κ hκ
  obtain ⟨s, hs, t, ht, hst⟩ := D1Aux.boundary (coxeterGraph M) (S := {x : B | κ x = x}) (x := x0)
    (y := y0) hx0 hy0 (hconn.preconnected x0 y0)
  have hsfix : κ s = s := hs
  have htfix : κ t ≠ t := ht
  have hsκt : (coxeterGraph M).Adj s (κ t) := by
    have := (adj_perm M κ hκ s t).mpr hst
    rwa [hsfix] at this
  have hκκ : κ (κ t) = t := by
    have := congrArg (fun g : Equiv.Perm B => g t) hk
    simpa using this
  have htne : t ≠ κ t := fun h => htfix h.symm
  have hκtfix : κ (κ t) ≠ κ t := by rw [hκκ]; exact htne
  have hcardS : Fintype.card ↥{x : B | κ x = x} = (Finset.univ.filter (fun x => κ x = x)).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  have hevS : Even (Fintype.card ↥{x : B | κ x = x}) := by
    rw [hcardS]; exact fixed_even κ hk hev
  have hbr : D1.IsBranch M s := by
    by_contra hnb
    have hle := le_two M hnb
    have hnofix : ∀ z, (coxeterGraph M).Adj s z → κ z ≠ z := by
      intro z hz
      rcases hle t (κ t) z hst hsκt hz with h | h | h
      · exact absurd h htne
      · subst h; exact hκtfix
      · subst h; exact htfix
    have hall : ∀ z : ↥{x : B | κ x = x}, z = ⟨s, hs⟩ := by
      intro z
      by_contra hzs
      obtain ⟨p⟩ := hpre ⟨s, hs⟩ z
      have hnn : ¬ p.Nil := fun hn => hzs hn.eq.symm
      have hadj := p.adj_snd hnn
      exact hnofix p.snd.1 hadj p.snd.2
    have hc1 : Fintype.card ↥{x : B | κ x = x} = 1 := Fintype.card_eq_one_iff.mpr ⟨⟨s, hs⟩, hall⟩
    rw [hc1] at hevS
    exact absurd hevS (by decide)
  have hl : ∀ a b : ↥{x : B | κ x = x}, ((coxeterGraph M).induce {x : B | κ x = x}).Adj ⟨s, hs⟩ a →
      ((coxeterGraph M).induce {x : B | κ x = x}).Adj ⟨s, hs⟩ b → a = b := by
    intro a b ha hb
    by_contra hab
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have ha' : (coxeterGraph M).Adj s a.1 := ha
    have hb' : (coxeterGraph M).Adj s b.1 := hb
    have haf : κ a.1 = a.1 := a.2
    have hbf : κ b.1 = b.1 := b.2
    have hta : t ≠ a.1 := fun h => htfix (by rw [h]; exact haf)
    have htb : t ≠ b.1 := fun h => htfix (by rw [h]; exact hbf)
    have hκa : κ t ≠ a.1 := fun h => hta (by
      have := congrArg κ h; rw [hκκ, haf] at this; exact this)
    have hκb : κ t ≠ b.1 := fun h => htb (by
      have := congrArg κ h; rw [hκκ, hbf] at this; exact this)
    have hsub : (↑({t, κ t, a.1, b.1} : Finset B) : Set B) ⊆ (coxeterGraph M).neighborSet s := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hst
      · exact hsκt
      · exact ha'
      · exact hb'
    have h4 : (({t, κ t, a.1, b.1} : Finset B)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab']
      · simp [hκa, hκb]
      · simp [htne, hta, htb]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, h4, hdeg s hbr] at this
    omega
  have hsum : ∑ x ∈ Finset.univ.filter (fun x => κ x = x), σ x =
      ∑ x : ↥{x : B | κ x = x}, σ x.1 :=
    Finset.sum_subtype _ (fun x => by simp) _
  rw [hsum]
  refine path_sum_even ((coxeterGraph M).induce {x : B | κ x = x}) hpre ?_ (fun x => σ x.1)
    (fun x => hσ x.1 x.2) (fun x y hxy => halt x.1 y.1 x.2 y.2 hxy) ⟨s, hs⟩ hl hevS
  intro v a b c ha hb hc3
  by_cases hv : D1.IsBranch M v.1
  · have hvs : v = ⟨s, hs⟩ := Subtype.ext (huniq _ _ hv hbr)
    rw [hvs] at ha hb
    exact Or.inl (hl a b ha hb)
  · rcases le_two M hv a.1 b.1 c.1 ha hb hc3 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))

end D8Aux

namespace D8Aux

open F26 SimpleGraph

open Classical in
theorem kappa_one_nobranch {B : Type} [Fintype B] (M : CoxeterMatrix B)
    (hT : (coxeterGraph M).IsTree) (hev : Even (Fintype.card B))
    (hnb : ∀ b : B, ¬ D1.IsBranch M b)
    (σ : B → ℤ) (hσ : ∀ x : B, σ x = 1 ∨ σ x = -1)
    (halt : ∀ x y : B, (coxeterGraph M).Adj x y → σ x = -σ y) :
    ∑ x : B, σ x = 0 := by
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr hT.1.nonempty
  have hnt : Nontrivial B := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hu, huniq⟩ := (degree_eq_one_iff_existsUnique_adj).mp hℓ
  refine path_sum_even (coxeterGraph M) hT.1.preconnected
    (fun v a b c ha hb hc => le_two M (hnb v) a b c ha hb hc) σ hσ halt ℓ ?_ hev
  intro a b ha hb
  rw [huniq a ha, huniq b hb]

open Classical in
theorem supp_preconn {V : Type} (H : SimpleGraph V) (C : H.ConnectedComponent) :
    (H.induce C.supp).Preconnected := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : H.connectedComponentMk x = C := hx
  have hy' : H.connectedComponentMk y = C := hy
  have hxy : H.Reachable x y := ConnectedComponent.eq.mp (hx'.trans hy'.symm)
  obtain ⟨p⟩ := hxy
  refine ⟨p.induce C.supp (fun v hv => ?_)⟩
  have hr : H.Reachable x v := ⟨p.takeUntil v hv⟩
  show H.connectedComponentMk v = C
  rw [← hx']
  exact (ConnectedComponent.eq.mpr hr).symm

theorem arm_nbr {B : Type} [Fintype B] (M : CoxeterMatrix B) (hconn : (coxeterGraph M).Connected)
    (b : B) (A : (D1Aux.Hb M b).ConnectedComponent) :
    ∃ ℓ : B, ∃ h : ℓ ∈ ({b}ᶜ : Set B), (coxeterGraph M).Adj b ℓ ∧
      (D1Aux.Hb M b).connectedComponentMk ⟨ℓ, h⟩ = A := by
  obtain ⟨y0, hy0⟩ := A.nonempty_supp
  have hy0A : D1Aux.InArm A y0.1 := ⟨y0.2, hy0⟩
  have hbA : ¬ D1Aux.InArm A b := fun h => h.ne rfl
  obtain ⟨s, hs, t, ht, hadj⟩ := D1Aux.boundary (coxeterGraph M) (S := {z | D1Aux.InArm A z})
    hy0A hbA (hconn.preconnected y0.1 b)
  have htb : t = b := by
    by_contra htb
    exact ht (D1Aux.inArm_of_adj hs hadj htb)
  subst htb
  obtain ⟨h, hmk⟩ := hs
  exact ⟨s, h, hadj.symm, hmk⟩

open Classical in
theorem arm_sum {B : Type} [Fintype B] (M : CoxeterMatrix B)
    (hT : (coxeterGraph M).IsTree)
    (huniq : ∀ b c : B, D1.IsBranch M b → D1.IsBranch M c → b = c)
    (σ : B → ℤ) (hσ : ∀ x : B, σ x = 1 ∨ σ x = -1)
    (halt : ∀ x y : B, (coxeterGraph M).Adj x y → σ x = -σ y)
    (b : B) (hb : D1.IsBranch M b) (A : (D1Aux.Hb M b).ConnectedComponent) :
    ∑ x : ↥A.supp, σ x.1.1 = if Odd A.supp.ncard then -σ b else 0 := by
  obtain ⟨ℓ, hℓ, hbℓ, hmk⟩ := arm_nbr M hT.1 b A
  have hnb : ∀ x : B, x ≠ b → ¬ D1.IsBranch M x := fun x hx hbr => hx (huniq x b hbr hb)
  have hpre : ((D1Aux.Hb M b).induce A.supp).Preconnected := supp_preconn _ A
  have hd : ∀ (v a c d : ↥A.supp), ((D1Aux.Hb M b).induce A.supp).Adj v a →
      ((D1Aux.Hb M b).induce A.supp).Adj v c → ((D1Aux.Hb M b).induce A.supp).Adj v d →
      a = c ∨ c = d ∨ a = d := by
    intro v a c d ha hc hd'
    have hv := Set.mem_compl_singleton_iff.mp v.1.2
    have := le_two M (hnb v.1.1 hv) a.1.1 c.1.1 d.1.1 ha hc hd'
    simpa [Subtype.ext_iff] using this
  have hl : ∀ a c : ↥A.supp, ((D1Aux.Hb M b).induce A.supp).Adj ⟨⟨ℓ, hℓ⟩, hmk⟩ a →
      ((D1Aux.Hb M b).induce A.supp).Adj ⟨⟨ℓ, hℓ⟩, hmk⟩ c → a = c := by
    intro a c ha hc
    have hℓb : ℓ ≠ b := Set.mem_compl_singleton_iff.mp hℓ
    have ha' : (coxeterGraph M).Adj ℓ a.1.1 := ha
    have hc' : (coxeterGraph M).Adj ℓ c.1.1 := hc
    have hab : a.1.1 ≠ b := Set.mem_compl_singleton_iff.mp a.1.2
    have hcb : c.1.1 ≠ b := Set.mem_compl_singleton_iff.mp c.1.2
    rcases le_two M (hnb ℓ hℓb) b a.1.1 c.1.1 hbℓ.symm ha' hc' with h | h | h
    · exact absurd h.symm hab
    · exact Subtype.ext (Subtype.ext h)
    · exact absurd h.symm hcb
  have hσ' : ∀ x : ↥A.supp, σ x.1.1 = 1 ∨ σ x.1.1 = -1 := fun x => hσ x.1.1
  have halt' : ∀ x y : ↥A.supp, ((D1Aux.Hb M b).induce A.supp).Adj x y → σ x.1.1 = -σ y.1.1 :=
    fun x y hxy => halt _ _ hxy
  have hcard : Fintype.card ↥A.supp = A.supp.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  split_ifs with hodd
  · have hne : ¬ Even (Fintype.card ↥A.supp) := by
      rw [hcard]; exact Nat.not_even_iff_odd.mpr hodd
    have := path_sum_odd ((D1Aux.Hb M b).induce A.supp) hpre hd (fun x => σ x.1.1) hσ' halt'
      ⟨⟨ℓ, hℓ⟩, hmk⟩ hl hne
    have h2 := halt b ℓ hbℓ
    simp only at this
    rw [this]
    linarith
  · have hev : Even (Fintype.card ↥A.supp) := by
      rw [hcard]; exact Nat.not_odd_iff_even.mp hodd
    exact path_sum_even ((D1Aux.Hb M b).induce A.supp) hpre hd (fun x => σ x.1.1) hσ' halt'
      ⟨⟨ℓ, hℓ⟩, hmk⟩ hl hev

end D8Aux

namespace D8Aux

open F26 SimpleGraph

open Classical in
theorem kappa_one_branch {B : Type} [Fintype B] (M : CoxeterMatrix B)
    (hT : (coxeterGraph M).IsTree)
    (huniq : ∀ b c : B, D1.IsBranch M b → D1.IsBranch M c → b = c)
    (hdeg : ∀ b : B, D1.IsBranch M b → ((coxeterGraph M).neighborSet b).ncard = 3)
    (hev : Even (Fintype.card B))
    (σ : B → ℤ) (hσ : ∀ x : B, σ x = 1 ∨ σ x = -1)
    (halt : ∀ x y : B, (coxeterGraph M).Adj x y → σ x = -σ y)
    (b : B) (hb : D1.IsBranch M b) :
    (Nat.card (D1.Arm M b) = 3 → (∀ A : D1.Arm M b, Odd A.supp.ncard) →
      ∑ x : B, σ x = -2 * σ b) ∧
    (¬ (Nat.card (D1.Arm M b) = 3 ∧ ∀ A : D1.Arm M b, Odd A.supp.ncard) → ∑ x : B, σ x = 0) := by
  have hsplit : ∑ x : B, σ x = σ b + ∑ A : D1.Arm M b, ∑ x : ↥A.supp, σ x.1.1 := by
    have h1 : ∑ x : B, σ x = σ b + ∑ x ∈ Finset.univ.erase b, σ x :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
    have h2 : ∑ x ∈ Finset.univ.erase b, σ x = ∑ x : ↥({b}ᶜ : Set B), σ x.1 :=
      Finset.sum_subtype _ (fun x => by simp) _
    have h3 : ∑ x : ↥({b}ᶜ : Set B), σ x.1 = ∑ A : D1.Arm M b,
        ∑ x ∈ Finset.univ.filter (fun x : ↥({b}ᶜ : Set B) =>
          (D1Aux.Hb M b).connectedComponentMk x = A), σ x.1 :=
      (Finset.sum_fiberwise _ _ _).symm
    have h4 : ∀ A : D1.Arm M b, ∑ x ∈ Finset.univ.filter (fun x : ↥({b}ᶜ : Set B) =>
          (D1Aux.Hb M b).connectedComponentMk x = A), σ x.1 = ∑ x : ↥A.supp, σ x.1.1 :=
      fun A => Finset.sum_subtype (p := fun x : ↥({b}ᶜ : Set B) => x ∈ A.supp) _
        (fun x => by simp [ConnectedComponent.mem_supp_iff]) (fun x : ↥({b}ᶜ : Set B) => σ x.1)
    rw [h1, h2, h3]
    exact congrArg _ (Finset.sum_congr rfl (fun A _ => h4 A))
  set k := (Finset.univ.filter (fun A : D1.Arm M b => Odd A.supp.ncard)).card with hk
  have hsum : ∑ x : B, σ x = σ b - (k : ℤ) * σ b := by
    rw [hsplit]
    have : ∀ A : D1.Arm M b, ∑ x : ↥A.supp, σ x.1.1 = if Odd A.supp.ncard then -σ b else 0 :=
      fun A => arm_sum M hT huniq σ hσ halt b hb A
    rw [Finset.sum_congr rfl (fun A _ => this A), Finset.sum_ite, Finset.sum_const_zero,
      Finset.sum_const]
    simp [hk]
    ring
  have hcardW : ∑ A : D1.Arm M b, A.supp.ncard = Fintype.card B - 1 := by
    have h1 : Fintype.card ↥({b}ᶜ : Set B) = Fintype.card B - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (p := fun x => x ∈ ({b}ᶜ : Set B))
        (q := fun x => x ≠ b) (fun x => by simp))]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h2 : Fintype.card ↥({b}ᶜ : Set B) = ∑ A : D1.Arm M b, (Finset.univ.filter
        (fun x : ↥({b}ᶜ : Set B) => (D1Aux.Hb M b).connectedComponentMk x = A)).card := by
      rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := fun x : ↥({b}ᶜ : Set B) =>
        (D1Aux.Hb M b).connectedComponentMk x) (t := Finset.univ) (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    have h3 : ∀ A : D1.Arm M b, (Finset.univ.filter
        (fun x : ↥({b}ᶜ : Set B) => (D1Aux.Hb M b).connectedComponentMk x = A)).card = A.supp.ncard := by
      intro A
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [← h1, h2]
    exact Finset.sum_congr rfl (fun A _ => (h3 A).symm)
  have hkodd : Odd k := by
    have h1 : (∑ A : D1.Arm M b, A.supp.ncard) % 2 = k % 2 := by
      rw [Finset.sum_nat_mod]
      have : ∀ A : D1.Arm M b, A.supp.ncard % 2 = if Odd A.supp.ncard then 1 else 0 := by
        intro A
        by_cases h : Odd A.supp.ncard
        · rw [if_pos h]; exact Nat.odd_iff.mp h
        · rw [if_neg h]
          exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
      rw [Finset.sum_congr rfl (fun A _ => this A), Finset.sum_boole]
      simp [hk]
    rw [hcardW] at h1
    obtain ⟨m, hm⟩ := hev
    have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr hT.1.nonempty
    rw [Nat.odd_iff]
    omega
  have hle3 : Nat.card (D1.Arm M b) ≤ 3 := by
    choose f hmem hadj hmk using fun A : D1.Arm M b => arm_nbr M hT.1 b A
    have hinj : Function.Injective f := by
      intro A A' h
      rw [← hmk A, ← hmk A']
      congr 1
      exact Subtype.ext h
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (D1.Arm M b)))
      (t := (coxeterGraph M).neighborSet b) f (fun A _ => (hadj A : (coxeterGraph M).Adj b (f A)))
      hinj.injOn (Set.toFinite _)
    rw [Set.ncard_univ, hdeg b hb] at this
    exact this
  have hkle : k ≤ Nat.card (D1.Arm M b) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  constructor
  · intro h3 hall
    have hk3 : k = 3 := by
      have : Finset.univ.filter (fun A : D1.Arm M b => Odd A.supp.ncard) = Finset.univ :=
        Finset.filter_true_of_mem (fun A _ => hall A)
      rw [hk, this, Finset.card_univ, ← Nat.card_eq_fintype_card, h3]
    rw [hsum, hk3]
    push_cast
    ring
  · intro hnot
    obtain ⟨m, hm⟩ := hkodd
    by_cases h3 : k = 3
    · exfalso
      apply hnot
      have hN : Nat.card (D1.Arm M b) = 3 := by omega
      refine ⟨hN, ?_⟩
      have hs : Finset.univ.filter (fun A : D1.Arm M b => Odd A.supp.ncard) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [← hk, h3, ← Nat.card_eq_fintype_card, hN]
      intro A
      have : A ∈ Finset.univ.filter (fun A : D1.Arm M b => Odd A.supp.ncard) := by
        rw [hs]; exact Finset.mem_univ A
      exact (Finset.mem_filter.mp this).2
    · have hk1 : k = 1 := by omega
      rw [hsum, hk1]
      simp

end D8Aux

theorem D8.unitProof_D8 : D8.UNIT_D8 := by
  unfold D8.UNIT_D8
  classical
  intro B W iF M iG iFi cs hirr hev κ hκ hk σ hσ halt
  have hD1 : D1.UNIT_D1 := D1.unitProof_D1
  unfold D1.UNIT_D1 at hD1
  obtain ⟨⟨hT, huniq, hdeg, -⟩, -, -⟩ := hD1 B W M cs hirr
  by_cases hκ1 : κ = 1
  · subst hκ1
    have hf : Finset.univ.filter (fun x : B => (1 : Equiv.Perm B) x = x) = Finset.univ := by
      ext x; simp
    have halt1 : ∀ x y : B, (F26.coxeterGraph M).Adj x y → σ x = -σ y :=
      fun x y hxy => halt x y rfl rfl hxy
    have hσ1 : ∀ x : B, σ x = 1 ∨ σ x = -1 := fun x => hσ x rfl
    rw [hf]
    constructor
    · intro b _ hb h3 hall
      exact (D8Aux.kappa_one_branch M hT huniq hdeg hev σ hσ1 halt1 b hb).1 h3 hall
    · intro hnot
      by_cases hbr : ∃ b, D1.IsBranch M b
      · obtain ⟨b, hb⟩ := hbr
        refine (D8Aux.kappa_one_branch M hT huniq hdeg hev σ hσ1 halt1 b hb).2 ?_
        rintro ⟨h3, hall⟩
        exact hnot ⟨rfl, b, hb, h3, hall⟩
      · push Not at hbr
        exact D8Aux.kappa_one_nobranch M hT hev hbr σ hσ1 halt1
  · constructor
    · intro b hk1
      exact absurd hk1 hκ1
    · intro _
      exact D8Aux.kappa_ne_one M hT.1 hT.2 huniq hdeg hev κ hκ hk hκ1 σ hσ halt
