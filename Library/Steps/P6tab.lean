/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.Steps.P6h34t
import all Library.Steps.P1c75r
public import Library.Steps.P6count
public import Library.Steps.P6h34t
public import Library.Base026.MainOpt
public import Library.Base060.Main
public import Library.Steps.P1c75r
public import Library.Steps.P4t22h
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6TAB

open F1 F16 F18 P6V

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `W` is of the type with Coxeter matrix `X`: the nodes can be numbered such that the Coxeter matrix is `X`. -/
def HasType (Q : CoxFactor) {n : ℕ} (X : CoxeterMatrix (Fin n)) : Prop :=
  ∃ e : Q.B ≃ Fin n, ∀ i j : Q.B, Q.M i j = X (e i) (e j)

/-- The column of Table 2 of a type: `w = |W|`, `h` the Coxeter number (the order of `c = c_b c_w`), `cl` the number of
clusters, `f` the number of facets of `X`, `N` the number of distinct last facets of link cycles, and `(h+1)^n = N`. -/
def Column (Q : CoxFactor) (w h cl f N : ℕ) : Prop :=
  Nat.card Q.G = w ∧
  orderOf (Q.chi.prod true * Q.chi.prod false) = h ∧
  (clusters Q.chi).card = cl ∧
  (facets (cpf Q.cs Q.chi)).card = f ∧
  (∀ o : Finset (Q.B →₀ ℝ) → ℤ, IsTopCycle Q.chi o → (∀ C ∈ clusters Q.chi, o C = 1 ∨ o C = -1) →
    ∀ θ η rk, P6LKGEN.OrderData Q.chi θ η rk →
      Nat.card {p : Finset (Q.B →₀ ℝ) × Q.G // P6COUNT.LastOfSomeLink Q.chi o θ η rk p} = N) ∧
  (h + 1) ^ Fintype.card Q.B = N

/-- The boundary map of `X` on the top chains (the facets, of dimension `n - 1`), with coefficients in `K`: the integer
boundary matrix, read in `K`. -/
noncomputable def topBoundary (K : Type) [CommRing K] (Q : CoxFactor) :
    (faces (cpf Q.cs Q.chi) ((Fintype.card Q.B : ℤ) - 1) → K) →ₗ[K] (faces (cpf Q.cs Q.chi) ((Fintype.card Q.B : ℤ) - 2) → K) :=
  ((bdMatrix (cpf Q.cs Q.chi) ((Fintype.card Q.B : ℤ) - 1) ((Fintype.card Q.B : ℤ) - 2)).map (Int.cast : ℤ → K)).mulVecLin

/-- The rows `r_p` and `f - r_p` of Table 2: `r` is the rank of the top boundary map over `F_p`, and `s = f - r`. -/
def RankRow (Q : CoxFactor) (p r s : ℕ) : Prop :=
  Module.finrank (ZMod p) (LinearMap.range (topBoundary (ZMod p) Q)) = r ∧ (facets (cpf Q.cs Q.chi)).card - r = s

/-- The columns `H_3` and `H_4` of Table 2, for each of the two colourings, with the rows `r_p` and `f - r_p` (`p = 1000003`) of
the column `H_3`; and for every type and every field the rank of the top boundary map is `f - (h+1)^n`. -/
def UNIT_P6TAB : Prop :=
  (∀ Q : CoxFactor,
    (HasType Q CoxeterMatrix.H₃ → Column Q 120 10 32 3840 1331 ∧ Nat.Prime 1000003 ∧ RankRow Q 1000003 2509 1331) ∧
    (HasType Q CoxeterMatrix.H₄ → Column Q 14400 30 280 4032000 923521)) ∧
  ∀ (K : Type) [Field K] (Q : CoxFactor),
    Module.finrank K (LinearMap.range (topBoundary K Q)) +
      (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B = (facets (cpf Q.cs Q.chi)).card

end P6TAB

namespace HXP6TABAux

open Finset F1 F16 F18 P6V P6TAB
set_option Elab.async false
set_option synthInstance.maxSize 1024
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private Coeff Vec cneg vneg simpleV cox rotate halfCoxeter allRoots labels compatible black gramTwice evalC decode decode_inj
  h3words h3_group_closed h3_word_nil h3_gram h3_colours group_sound group_complete groupCodes Represents represents_unique
  h4_gram h4_colours h4_group_order allRoots_decode labels_decode cluster_decode h3_roots_closed h3_roots_start h3_rotate_period
  h4_roots_certificate from Library.Steps.P6h34t

/-! ### Counting cliques -/

section Clique

variable {ι : Type} (R : ι → ι → Bool)

def stepC (f : List ι → ℕ) : List ι → ℕ
  | [] => 0
  | a :: l => f (l.filter (R a)) + stepC f l

def cnt : ℕ → List ι → ℕ
  | 0 => fun _ => 1
  | k + 1 => stepC R (cnt k)

variable [DecidableEq ι]

def cliques (k : ℕ) (s : Finset ι) : Finset (Finset ι) :=
  (s.powersetCard k).filter fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b → R a b = true

theorem card_cliques (hs : ∀ a b, R a b = R b a) (k : ℕ) : ∀ l : List ι, l.Nodup → (cliques R k l.toFinset).card = cnt R k l := by
  induction k with
  | zero => intro l _; rw [cliques, powersetCard_zero, filter_singleton, ite_eq_left (by simp), card_singleton]; rfl
  | succ k ih =>
    intro l
    induction l with
    | nil => intro _; simp [cliques, cnt, stepC]
    | cons a l il =>
      intro hn
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hn
      have ha' : a ∉ l.toFinset := by simpa using ha
      have h1 : cliques R (k + 1) (a :: l).toFinset =
          cliques R (k + 1) l.toFinset ∪ (cliques R k (l.filter (R a)).toFinset).image (insert a) := by
        ext t
        simp only [cliques, List.toFinset_cons, powersetCard_succ_insert ha', mem_union, mem_filter, mem_image,
          mem_powersetCard]
        constructor
        · rintro ⟨h | ⟨u, ⟨hu, hc⟩, rfl⟩, hR⟩
          · exact Or.inl ⟨h, hR⟩
          · refine Or.inr ⟨u, ⟨⟨fun b hb => ?_, hc⟩, fun b hb d hd => hR b (mem_insert_of_mem hb) d (mem_insert_of_mem hd)⟩, rfl⟩
            have hne : a ≠ b := fun h => ha' (h ▸ hu hb)
            have := hR a (mem_insert_self _ _) b (mem_insert_of_mem hb) hne
            simpa [this] using hu hb
        · rintro (⟨h, hR⟩ | ⟨u, ⟨⟨hu, hc⟩, hR⟩, rfl⟩)
          · exact ⟨Or.inl h, hR⟩
          · have hu' : ∀ b ∈ u, b ∈ l ∧ R a b = true := fun b hb => by simpa using hu hb
            refine ⟨Or.inr ⟨u, ⟨fun b hb => by simpa using (hu' b hb).1, hc⟩, rfl⟩, ?_⟩
            intro b hb d hd hbd
            rcases mem_insert.1 hb with e1 | hb1 <;> rcases mem_insert.1 hd with e2 | hd1
            · exact absurd (e1.trans e2.symm) hbd
            · rw [e1]; exact (hu' d hd1).2
            · rw [hs, e2]; exact (hu' b hb1).2
            · exact hR b hb1 d hd1 hbd
      have hnot : ∀ t ∈ cliques R k (l.filter (R a)).toFinset, a ∉ t := fun t ht h => by
        have := (mem_powersetCard.1 (mem_filter.1 ht).1).1 h
        exact ha (by simpa using (List.mem_filter.1 (List.mem_toFinset.1 this)).1)
      rw [h1, card_union_of_disjoint, card_image_of_injOn, ih _ (hl.filter _), il hl, add_comm]
      · rfl
      · intro t ht u hu htu
        rw [← erase_insert (hnot t ht), ← erase_insert (hnot u hu)]
        exact congrArg (fun s => s.erase a) htu
      · refine disjoint_left.2 fun t ht h => ?_
        obtain ⟨u, -, rfl⟩ := mem_image.1 h
        exact ha' ((mem_powersetCard.1 (mem_filter.1 ht).1).1 (mem_insert_self _ _))

end Clique

/-! ### Facets -/

theorem gammaC_le (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) : f.card ≤ Fintype.card Q.B :=
  (F60.gamma_pure Q.cs Q.chi f hf).1

theorem mem_clusters (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) :
    f ∈ clusters Q.chi ↔ f ∈ gammaC Q.chi ∧ f.card = Fintype.card Q.B := by
  classical
  let : LinearOrder (Q.B →₀ ℝ) := P6V.rootOrder Q.B
  change f ∈ F1.facets (gammaC Q.chi) ↔ _
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨-, g, hg, hfg, hc⟩ := F60.gamma_pure Q.cs Q.chi f hf
    exact ⟨hf, (congrArg card (hm g hg hfg)).trans hc⟩
  · rintro ⟨hf, hc⟩
    exact ⟨hf, fun g hg hfg => eq_of_subset_of_card_le hfg (hc ▸ gammaC_le Q hg)⟩

theorem card_facets (Q : CoxFactor) : (facets (cpf Q.cs Q.chi)).card = Nat.card Q.G * (clusters Q.chi).card := by
  classical
  let : Fintype Q.G := Fintype.ofFinite _
  have h : facets (cpf Q.cs Q.chi) =
      ((clusters Q.chi) ×ˢ (univ : Finset Q.G)).image fun p => F60.Ridge.FF Q.cs Q.chi p.1 p.2 := by
    ext s
    rw [F60.Ridge.facet_iff, mem_image]
    constructor
    · rintro ⟨f, hf, hc, u, rfl⟩
      exact ⟨(f, u), mem_product.2 ⟨(mem_clusters Q f).2 ⟨hf, hc⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨f, u⟩, hp, rfl⟩
      obtain ⟨hf, hc⟩ := (mem_clusters Q f).1 (mem_product.1 hp).1
      exact ⟨f, hf, hc, u, rfl⟩
  rw [h, card_image_of_injOn, card_product, card_univ, ← Nat.card_eq_fintype_card, mul_comm]
  rintro ⟨f, u⟩ hp ⟨f', u'⟩ - hff
  have h1 := F60.Ridge.FF_inj_f Q.cs Q.chi hff
  dsimp only at h1 hff
  subst h1
  obtain ⟨hf, hc⟩ := (mem_clusters Q f).1 (mem_product.1 hp).1
  exact Prod.ext rfl (F60.Ridge.FF_inj_u Q.cs Q.chi (F60.cluster_stab Q.cs Q.chi f hf hc).1 hff)

/-! ### The labels as orbits of the rotation -/

/-- `R^k (-α_s)` in coefficient vectors. -/
private def orb (n : ℕ) (b : Bool) (p : Fin n × ℕ) : Vec n := (rotate b)^[p.2] (vneg (simpleV p.1))

/-- the pairs (node, step) -/
private def idx (n P : ℕ) : List (Fin n × ℕ) := (List.finRange n).flatMap fun s => (List.range P).map fun k => (s, k)

/-- compatibility on the pairs, from a table of bits: bit `m` of `Z s t` says that the coefficient of `α_s` in `R^m (-α_t)` is 0 -/
private def rel (n P : ℕ) (Z : Fin n → Fin n → ℕ) (p q : Fin n × ℕ) : Bool := (Z p.1 q.1).testBit ((q.2 + P - p.2) % P)

/-- the finite facts about the rotation that the count uses -/
private structure Cert (n : ℕ) (b : Bool) (Z : Fin n → Fin n → ℕ) (N : ℕ) : Prop where
  per : ∀ a ∈ labels n, (rotate b)^[halfCoxeter n + 1] a = a
  lab : labels n = ((idx n (halfCoxeter n + 1)).map (orb n b)).toFinset
  ret : ∀ s i : Fin n, ∀ m : Fin (halfCoxeter n + 1), orb n b (s, m.val) = vneg (simpleV i) ↔ (m.val = 0 ∧ s = i)
  bit : ∀ s t : Fin n, ∀ m : Fin (halfCoxeter n + 1), orb n b (t, m.val) s = (0, 0) ↔ (Z s t).testBit m.val = true
  sym : ∀ p ∈ idx n (halfCoxeter n + 1), ∀ q ∈ idx n (halfCoxeter n + 1),
    rel n (halfCoxeter n + 1) Z p q = rel n (halfCoxeter n + 1) Z q p
  num : cnt (rel n (halfCoxeter n + 1) Z) n (idx n (halfCoxeter n + 1)) = N

private def Z3 : Bool → Fin 3 → Fin 3 → ℕ
  | false => ![![20, 3, 35], ![33, 0, 33], ![35, 3, 0]]
  | true => ![![20, 33, 35], ![3, 0, 3], ![35, 33, 0]]

private def Z4 : Bool → Fin 4 → Fin 4 → ℕ
  | false => ![![26924, 16395, 32771, 32775], ![40965, 0, 32769, 32771], ![32771, 3, 0, 3], ![49155, 32771, 32769, 0]]
  | true => ![![26924, 40965, 32771, 49155], ![16395, 0, 3, 32771], ![32771, 32769, 0, 32769], ![32775, 32771, 3, 0]]

-- `maxHeartbeats 0` in this file marks finite checks that the kernel evaluates (`decide +kernel`).
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cert3 (b : Bool) : Cert 3 b (Z3 b) 32 := by
  refine ⟨h3_rotate_period b, ?_, ?_, ?_, ?_, ?_⟩ <;> cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_per (b : Bool) : ∀ a ∈ labels 4, (rotate b)^[halfCoxeter 4 + 1] a = a := by
  cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_num (b : Bool) : cnt (rel 4 (halfCoxeter 4 + 1) (Z4 b)) 4 (idx 4 (halfCoxeter 4 + 1)) = 280 := by
  cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_sym (b : Bool) : ∀ p ∈ idx 4 (halfCoxeter 4 + 1), ∀ q ∈ idx 4 (halfCoxeter 4 + 1),
    rel 4 (halfCoxeter 4 + 1) (Z4 b) p q = rel 4 (halfCoxeter 4 + 1) (Z4 b) q p := by
  cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_ret (b : Bool) : ∀ s i : Fin 4, ∀ m : Fin (halfCoxeter 4 + 1),
    orb 4 b (s, m.val) = vneg (simpleV i) ↔ (m.val = 0 ∧ s = i) := by
  cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_bit (b : Bool) : ∀ s t : Fin 4, ∀ m : Fin (halfCoxeter 4 + 1),
    orb 4 b (t, m.val) s = (0, 0) ↔ (Z4 b s t).testBit m.val = true := by
  cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_lab (b : Bool) : labels 4 = ((idx 4 (halfCoxeter 4 + 1)).map (orb 4 b)).toFinset := by
  cases b <;> decide +kernel

private theorem cert4 (b : Bool) : Cert 4 b (Z4 b) 280 :=
  ⟨h4_per b, h4_lab b, h4_ret b, h4_bit b, h4_sym b, h4_num b⟩

/-! ### The number of clusters -/

section Count

variable {n : ℕ} {b : Bool} {Z : Fin n → Fin n → ℕ} {N : ℕ}

private theorem mem_idx {P : ℕ} (p : Fin n × ℕ) : p ∈ idx n P ↔ p.2 < P := by
  simp [idx, Prod.ext_iff]

private theorem nodup_idx (P : ℕ) : (idx n P).Nodup := by
  have h : idx n P = (List.finRange n).product (List.range P) := rfl
  rw [h]
  exact (List.nodup_finRange n).product List.nodup_range

private theorem orb_mem (hC : Cert n b Z N) {p : Fin n × ℕ} (hp : p.2 < halfCoxeter n + 1) : orb n b p ∈ labels n := by
  rw [hC.lab, List.mem_toFinset]
  exact List.mem_map_of_mem ((mem_idx p).2 hp)

private theorem orb_shift (p : Fin n × ℕ) (k : ℕ) : (rotate b)^[k] (orb n b p) = orb n b (p.1, k + p.2) := by
  rw [orb, orb, Function.iterate_add_apply]

private theorem orb_mod (hC : Cert n b Z N) (s : Fin n) (k : ℕ) :
    orb n b (s, k) = orb n b (s, k % (halfCoxeter n + 1)) := by
  have h0 := orb_mem hC (p := (s, 0)) (Nat.succ_pos _)
  have hp : Function.IsPeriodicPt (rotate b) (halfCoxeter n + 1) (orb n b (s, 0)) := hC.per _ h0
  have h := hp.iterate_mod_apply k
  rw [orb_shift, orb_shift] at h
  simpa using h.symm

private theorem compat_iff (hC : Cert n b Z N) {p q : Fin n × ℕ} (hp : p.2 < halfCoxeter n + 1) (hq : q.2 < halfCoxeter n + 1) :
    compatible b (orb n b p) (orb n b q) ↔ rel n (halfCoxeter n + 1) Z p q = true := by
  set P := halfCoxeter n + 1 with hP
  have hbit (s t : Fin n) (k : ℕ) : orb n b (t, k) s = (0, 0) ↔ (Z s t).testBit (k % P) = true := by
    rw [orb_mod hC, ← hC.bit s t ⟨k % P, Nat.mod_lt _ (Nat.succ_pos _)⟩]
  have hret (s i : Fin n) (k : ℕ) : orb n b (s, k) = vneg (simpleV i) ↔ (k % P = 0 ∧ s = i) := by
    rw [orb_mod hC, ← hC.ret s i ⟨k % P, Nat.mod_lt _ (Nat.succ_pos _)⟩]
  unfold rel
  constructor
  · rintro ⟨k, i, h1, h2⟩
    rw [orb_shift, hret] at h1
    rw [orb_shift, hbit] at h2
    obtain ⟨h0, rfl⟩ := h1
    have hk := k.isLt
    have he : (q.2 + P - p.2) % P = (k.val + q.2) % P := by
      have : (k.val + p.2) % P = 0 := h0
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero this
      rcases c with _ | _ | c
      · have hk0 : k.val = 0 := by omega
        have hp0 : p.2 = 0 := by omega
        rw [hk0, hp0, Nat.sub_zero, Nat.add_mod_right, zero_add]
      · have : q.2 + P - p.2 = k.val + q.2 := by omega
        rw [this]
      · exfalso
        have : P * (c + 1 + 1) = P * c + P + P := by ring
        omega
    rw [he]
    exact h2
  · intro h
    refine ⟨⟨(P - p.2) % P, Nat.mod_lt _ (Nat.succ_pos _)⟩, p.1, ?_, ?_⟩
    · rw [orb_shift, hret]
      refine ⟨?_, rfl⟩
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hp.le, Nat.mod_self]
    · rw [orb_shift, hbit, Nat.mod_add_mod, show P - p.2 + q.2 = q.2 + P - p.2 by omega]
      exact h

private theorem orb_inj (hC : Cert n b Z N) {p q : Fin n × ℕ} (hp : p.2 < halfCoxeter n + 1) (hq : q.2 < halfCoxeter n + 1)
    (h : orb n b p = orb n b q) : p = q := by
  set P := halfCoxeter n + 1 with hP
  have hret (s i : Fin n) (k : ℕ) : orb n b (s, k) = vneg (simpleV i) ↔ (k % P = 0 ∧ s = i) := by
    rw [orb_mod hC, ← hC.ret s i ⟨k % P, Nat.mod_lt _ (Nat.succ_pos _)⟩]
  have h1 := congrArg (rotate b)^[P - q.2] h
  rw [orb_shift, orb_shift, Nat.sub_add_cancel hq.le] at h1
  have h2 := (hret q.1 q.1 P).2 ⟨Nat.mod_self _, rfl⟩
  rw [h2, hret] at h1
  obtain ⟨h3, h4⟩ := h1
  refine Prod.ext h4 ?_
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
  rcases c with _ | _ | c
  · omega
  · omega
  · exfalso
    have : P * (c + 1 + 1) = P * c + P + P := by ring
    omega

private theorem card_clusters_model (hC : Cert n b Z N) :
    (((labels n).powersetCard n).filter fun t => ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible b a d).card = N := by
  classical
  set P := halfCoxeter n + 1 with hP
  let R : Fin n × ℕ → Fin n × ℕ → Bool := fun p q => rel n P Z p q && rel n P Z q p
  have hR : ∀ p ∈ idx n P, ∀ q ∈ idx n P, R p q = rel n P Z p q := fun p hp q hq => by
    have h := hC.sym q hq p hp
    rw [← hP] at h
    change (rel n P Z p q && rel n P Z q p) = _
    rw [h, Bool.and_self]
  have hcnt : ∀ k (l : List (Fin n × ℕ)), (∀ p ∈ l, p ∈ idx n P) → cnt R k l = cnt (rel n P Z) k l := by
    intro k
    induction k with
    | zero => intro l _; rfl
    | succ k ih =>
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l il =>
        intro hl
        have ha := hl a (List.mem_cons_self)
        have hl' : ∀ p ∈ l, p ∈ idx n P := fun p hp => hl p (List.mem_cons_of_mem _ hp)
        have hf : l.filter (R a) = l.filter (rel n P Z a) := List.filter_congr fun q hq => hR a ha q (hl' q hq)
        change cnt R k (l.filter (R a)) + cnt R (k + 1) l = cnt (rel n P Z) k (l.filter (rel n P Z a)) + cnt (rel n P Z) (k + 1) l
        rw [il hl', hf, ih _ fun p hp => hl' p (List.mem_filter.1 hp).1]
  have h1 := card_cliques R (fun p q => Bool.and_comm _ _) n (idx n P) (nodup_idx P)
  rw [hcnt n _ fun p hp => hp, hC.num] at h1
  rw [← h1]
  have hinj : Set.InjOn (orb n b) ((idx n P).toFinset : Set (Fin n × ℕ)) := fun p hp q hq h =>
    orb_inj hC ((mem_idx p).1 (List.mem_toFinset.1 hp)) ((mem_idx q).1 (List.mem_toFinset.1 hq)) h
  have hlab : labels n = (idx n P).toFinset.image (orb n b) := by
    rw [hC.lab]; ext x; simp only [List.mem_toFinset, List.mem_map, mem_image, hP]
  symm
  apply card_bij (fun t _ => t.image (orb n b))
  · intro t ht
    obtain ⟨h2, h3⟩ := mem_filter.1 ht
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨hlab ▸ image_subset_image h4, ?_⟩, ?_⟩
    · rw [card_image_of_injOn (hinj.mono (by exact_mod_cast h4)), h5]
    · intro a ha d hd had
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hd
      have hp' := List.mem_toFinset.1 (h4 hp)
      have hq' := List.mem_toFinset.1 (h4 hq)
      rw [compat_iff hC ((mem_idx p).1 hp') ((mem_idx q).1 hq')]
      have := h3 p hp q hq fun h => had (h ▸ rfl)
      rwa [hR p hp' q hq'] at this
  · intro t ht u hu h
    have h4 := (mem_powersetCard.1 (mem_filter.1 ht).1).1
    have h5 := (mem_powersetCard.1 (mem_filter.1 hu).1).1
    have h' := congrArg (fun s : Finset (Vec n) => (s : Set (Vec n))) h
    simp only [coe_image] at h'
    exact coe_injective ((hinj.image_eq_image_iff (coe_subset.2 h4) (coe_subset.2 h5)).1 h')
  · intro u hu
    obtain ⟨h2, h3⟩ := mem_filter.1 hu
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
    refine ⟨(idx n P).toFinset.filter fun p => orb n b p ∈ u, ?_, ?_⟩
    · have him : ((idx n P).toFinset.filter fun p => orb n b p ∈ u).image (orb n b) = u := by
        ext x
        simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨p, ⟨-, hp⟩, rfl⟩; exact hp
        · intro hx
          have := h4 hx
          rw [hlab] at this
          obtain ⟨p, hp, rfl⟩ := mem_image.1 this
          exact ⟨p, ⟨hp, hx⟩, rfl⟩
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩, ?_⟩
      · rw [← card_image_of_injOn (hinj.mono (by exact_mod_cast filter_subset _ _)), him, h5]
      · intro p hp q hq hpq
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
        have hp' := List.mem_toFinset.1 hp1
        have hq' := List.mem_toFinset.1 hq1
        rw [hR p hp' q hq', ← compat_iff hC ((mem_idx p).1 hp') ((mem_idx q).1 hq')]
        exact h3 _ hp2 _ hq2 fun h => hpq (hinj hp1 hq1 h)
    · ext x
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩; exact hp
      · intro hx
        have := h4 hx
        rw [hlab] at this
        obtain ⟨p, hp, rfl⟩ := mem_image.1 this
        exact ⟨p, ⟨hp, hx⟩, rfl⟩

end Count

/-! ### The two columns -/

section Columns

private theorem clusters_card (Q : CoxFactor) {n : ℕ} (e : Q.B ≃ Fin n) (b : Bool)
    (hg : ∀ i j : Fin n, evalC (gramTwice i j) = 2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))
    (hb : ∀ i, Q.chi.colour (e.symm i) = black b i) (hl : aPos Q.cs = (labels n).image (decode e))
    {Z : Fin n → Fin n → ℕ} {N : ℕ} (hC : Cert n b Z N) : (clusters Q.chi).card = N := by
  classical
  have h : clusters Q.chi = (((labels n).powersetCard n).filter fun t => ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible b a d).image
      (fun t => t.image (decode e)) := by
    ext f
    rw [mem_clusters, mem_image]
    constructor
    · rintro ⟨hf, hc⟩
      have hs : f ⊆ (labels n).image (decode e) := hl ▸ ((F16.CpfApi.mem_gammaC_iff Q.chi f).1 hf).1
      obtain ⟨t, ht, rfl⟩ := subset_image_iff.1 hs
      refine ⟨t, mem_filter.2 ⟨mem_powersetCard.2 ⟨by exact_mod_cast ht, ?_⟩,
        ((cluster_decode Q e b hg hb hl hC.per t).1 hf).2⟩, rfl⟩
      rwa [card_image_of_injective _ (decode_inj e), Fintype.card_congr e, Fintype.card_fin] at hc
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
      refine ⟨(cluster_decode Q e b hg hb hl hC.per t).2 ⟨h3, h2⟩, ?_⟩
      rw [card_image_of_injective _ (decode_inj e), h4, Fintype.card_congr e, Fintype.card_fin]
  rw [h, card_image_of_injective _ (image_injective (decode_inj e)), card_clusters_model hC]

private theorem order_of_roots (Q : CoxFactor) {n h : ℕ} (e : Q.B ≃ Fin n) (hn : 0 < n)
    (hr : roots Q.cs = ↑((allRoots n).image (decode e))) (hc : (allRoots n).card = n * h) :
    orderOf (Q.chi.prod true * Q.chi.prod false) = h := by
  classical
  let χ₁ : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have h1 : (roots Q.cs).ncard = Fintype.card Q.B * orderOf (Q.chi.prod true * Q.chi.prod false) :=
    F26.coxnum Q.cs Q.irr χ₁
  rw [hr, Set.ncard_coe_finset, card_image_of_injective _ (decode_inj e), hc, Fintype.card_congr e, Fintype.card_fin] at h1
  exact (Nat.eq_of_mul_eq_mul_left hn h1).symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h3_roots_card : (allRoots 3).card = 3 * 10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_roots_card : (allRoots 4).card = 4 * 30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h3_codes_card : (groupCodes h3words).card = 120 := by decide +kernel

private theorem h3_group_order (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) : Nat.card Q.G = 120 := by
  classical
  have hg := h3_gram Q e hm
  have hc := group_complete Q e hg h3_word_nil h3_group_closed
  have hs : ∀ g : groupCodes h3words, ∃ u : Q.G, Represents e Q.cs u g.1 := fun g => group_sound Q e hg g.2
  choose u hu using hs
  have hbij : Function.Bijective u := by
    constructor
    · intro g g' h
      have h1 := hu g
      have h2 := hu g'
      rw [h] at h1
      apply Subtype.ext
      funext j
      exact decode_inj e ((h1 j).symm.trans (h2 j))
    · intro v
      obtain ⟨g, hg', hv⟩ := hc v
      exact ⟨⟨g, hg'⟩, represents_unique e Q.cs (hu ⟨g, hg'⟩) hv⟩
  rw [← Nat.card_congr (Equiv.ofBijective u hbij), Nat.card_eq_fintype_card, Fintype.card_coe, h3_codes_card]

private theorem h3_roots' (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) : roots Q.cs = ↑((allRoots 3).image (decode e)) :=
  allRoots_decode Q e (h3_gram Q e hm) h3_roots_start h3_roots_closed

private theorem h4_roots' (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) : roots Q.cs = ↑((allRoots 4).image (decode e)) :=
  allRoots_decode Q e (h4_gram Q e hm) h4_roots_certificate.1 h4_roots_certificate.2

private theorem h4_order' (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) : Nat.card Q.G = 14400 := h4_group_order Q e hm

private theorem h3_clusters (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) : (clusters Q.chi).card = 32 :=
  clusters_card Q e _ (h3_gram Q e hm) (h3_colours Q e hm) (labels_decode Q e (h3_roots' Q e hm)) (cert3 _)

private theorem h4_clusters (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) : (clusters Q.chi).card = 280 :=
  clusters_card Q e _ (h4_gram Q e hm) (h4_colours Q e hm) (labels_decode Q e (h4_roots' Q e hm)) (cert4 _)

private theorem column (Q : CoxFactor) {n w h cl f N : ℕ} (e : Q.B ≃ Fin n) (hn : 2 ≤ n) (hw : Nat.card Q.G = w)
    (hh : orderOf (Q.chi.prod true * Q.chi.prod false) = h) (hc : (clusters Q.chi).card = cl)
    (hf : w * cl = f) (hN : (h + 1) ^ n = N) : Column Q w h cl f N := by
  have hcard : Fintype.card Q.B = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  refine ⟨hw, hh, hc, by rw [card_facets, hw, hc, hf], ?_, by rw [hcard, hN]⟩
  intro o ho h1 θ η rk hd
  have h2 := ((P6COUNT.unitProof_P6COUNT.1 Q.B Q.G Q.M Q.cs Q.irr (hcard ▸ hn) Q.chi).2 o ho h1 θ η rk hd).2.2
  rw [h2, hcard, show Q.chi.order = h from hh, hN]

end Columns

end HXP6TABAux

open private HXP1C75RAux.homology_vanishes_iff HXP1C75RAux.split_differentials HXP1C75RAux.exact_of_cast_homotopy from Library.Steps.P1c75r

namespace HXP6RANKAux

open F1 F16 F18 P6V P6TAB HXP6TABAux

section Gen

variable (K : Type) [Field K] {V : Type} [LinearOrder V]

/-- The boundary map over `K`. -/
noncomputable def bk (X : Finset (Finset V)) (m n : ℤ) : (faces X m → K) →ₗ[K] (faces X n → K) :=
  ((bdMatrix X m n).map (Int.cast : ℤ → K)).mulVecLin

theorem bk_bk {X : Finset (Finset V)} (hX : IsComplex X) (m n k : ℤ) (x : faces X m → K) :
    bk K X n k (bk K X m n x) = 0 := by
  have h : bdMatrix X n k * bdMatrix X m n = 0 := by
    have h1 : (bd X n k).comp (bd X m n) = 0 := LinearMap.ext fun x => F6.RelChain.bdBd X hX.2 m n k x
    have h2 := congrArg LinearMap.toMatrix' h1
    rwa [LinearMap.toMatrix'_comp, bd, bd, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin', map_zero] at h2
  unfold bk
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have h3 := congrArg (fun U => U.map (Int.castRingHom K)) h
  simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero (Int.castRingHom K))] at h3
  change ((bdMatrix X n k).map (Int.castRingHom K) * (bdMatrix X m n).map (Int.castRingHom K)).mulVec x = 0
  rw [h3, Matrix.zero_mulVec]

variable {X : Finset (Finset V)} (hX : IsComplex X) (hZ : ∀ i : ℤ, i ≠ dim X → Subsingleton (homology X i))

include hX hZ

omit hX in
theorem exZ (i : ℤ) (hi : i < dim X) : LinearMap.ker (bd X i (i - 1)) ≤ LinearMap.range (bd X (i + 1) i) :=
  (HXP1C75RAux.homology_vanishes_iff _ _).1 (hZ i hi.ne)

theorem exK (i : ℤ) (hi : i < dim X) : LinearMap.ker (bk K X i (i - 1)) ≤ LinearMap.range (bk K X (i + 1) i) := by
  have hprev := exZ hZ (i - 1) (by omega)
  rw [sub_add_cancel] at hprev
  obtain ⟨s, t, hst⟩ := HXP1C75RAux.split_differentials
    (bd X (i + 1) i) (bd X i (i - 1)) (bd X (i - 1) (i - 1 - 1)) (exZ hZ i hi) hprev
    (F6.RelChain.bdBd X hX.2 i (i - 1) (i - 1 - 1))
  exact HXP1C75RAux.exact_of_cast_homotopy K (bdMatrix X (i + 1) i) (bdMatrix X i (i - 1)) s t hst

theorem addK (n : ℤ) (hn : n ≤ dim X) :
    Module.finrank K (LinearMap.ker (bk K X (n - 1) (n - 1 - 1))) + Module.finrank K (LinearMap.ker (bk K X n (n - 1))) =
      (faces X n).card := by
  have he : LinearMap.range (bk K X n (n - 1)) = LinearMap.ker (bk K X (n - 1) (n - 1 - 1)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact bk_bk K hX _ _ _ x
    · have h := exK K hX hZ (n - 1) (by omega)
      rwa [sub_add_cancel] at h
  have hr := (bk K X n (n - 1)).finrank_range_add_finrank_ker
  rw [he] at hr
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hr

theorem addZ (n : ℤ) (hn : n ≤ dim X) :
    Module.finrank ℤ (LinearMap.ker (bd X (n - 1) (n - 1 - 1))) + Module.finrank ℤ (LinearMap.ker (bd X n (n - 1))) =
      (faces X n).card := by
  have he : LinearMap.range (bd X n (n - 1)) = LinearMap.ker (bd X (n - 1) (n - 1 - 1)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact F6.RelChain.bdBd X hX.2 _ _ _ x
    · have h := exZ hZ (n - 1) (by omega)
      rwa [sub_add_cancel] at h
  have hr := (LinearMap.ker (bd X n (n - 1))).finrank_quotient_add_finrank
  rw [(bd X n (n - 1)).quotKerEquivRange.finrank_eq, he] at hr
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hr

theorem same_rank (k : ℕ) : ∀ n : ℤ, n = (k : ℤ) - 2 → n ≤ dim X →
    Module.finrank K (LinearMap.ker (bk K X n (n - 1))) = Module.finrank ℤ (LinearMap.ker (bd X n (n - 1))) := by
  induction k with
  | zero =>
    intro n hn _
    have := Sphere.isEmpty_faces_of_lt X n (by push_cast at hn; omega)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  | succ k ih =>
    intro n hn hd
    have h1 := addK K hX hZ n hd
    have h2 := addZ hX hZ n hd
    have h3 := ih (n - 1) (by push_cast at hn; omega) (by omega)
    omega

omit hX hZ in
theorem topZ : Module.finrank ℤ (homology X (dim X)) = Module.finrank ℤ (LinearMap.ker (bd X (dim X) (dim X - 1))) := by
  have : IsEmpty (faces X (dim X + 1)) := ⟨fun t => by
    obtain ⟨ht, hc⟩ := (Sphere.mem_faces X _ _).1 t.property
    have hle := F10.PureConn.card_le_dim ht
    omega⟩
  have hb : (LinearMap.range (bd X (dim X + 1) (dim X))).comap (LinearMap.ker (bd X (dim X) (dim X - 1))).subtype = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro z hz
    obtain ⟨w, hw⟩ := hz
    apply Subtype.ext
    change bd X (dim X + 1) (dim X) w = z.val at hw
    change z.val = 0
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact (Submodule.quotEquivOfEqBot _ hb).finrank_eq

end Gen

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem facets_top (Q : CoxFactor) :
    facets (cpf Q.cs Q.chi) = faces (cpf Q.cs Q.chi) ((Fintype.card Q.B : ℤ) - 1) := by
  classical
  obtain ⟨_, hd, _⟩ := P4T22H.unitProof_P4T22H Q
  ext s
  rw [Sphere.mem_faces]
  constructor
  · intro hs
    refine ⟨(F1.Glue.mem_facets_iff.1 hs).1, ?_⟩
    obtain ⟨f, hf, hc, u, rfl⟩ := (F60.Ridge.facet_iff Q.cs Q.chi _).1 hs
    rw [F60.Ridge.card_FF, hc]; ring
  · rintro ⟨hs, hc⟩
    refine F1.Glue.mem_facets_iff.2 ⟨hs, fun t ht hst => Finset.eq_of_subset_of_card_le hst ?_⟩
    have := F10.PureConn.card_le_dim ht
    omega

/-- Over every field the rank of the top boundary map is `f - (h+1)^n`. -/
theorem rank_top (K : Type) [Field K] (Q : CoxFactor) :
    Module.finrank K (LinearMap.range (topBoundary K Q)) +
      (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B = (facets (cpf Q.cs Q.chi)).card := by
  classical
  obtain ⟨h1, hd, _, _, hr⟩ := P4T22H.unitProof_P4T22H Q
  have hX : IsComplex (cpf Q.cs Q.chi) := F16.cpf_isComplex Q.cs Q.chi
  have hpos : 0 < Fintype.card Q.B := Fintype.card_pos_iff.mpr Q.irr.1
  have e1 := same_rank K hX h1 (Fintype.card Q.B + 1) (dim (cpf Q.cs Q.chi)) (by rw [hd]; push_cast; ring) le_rfl
  rw [← topZ, hr, hd, show (Fintype.card Q.B : ℤ) - 1 - 1 = (Fintype.card Q.B : ℤ) - 2 by ring] at e1
  have e2 := (topBoundary K Q).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at e2
  rw [← e1, facets_top]
  exact e2

end HXP6RANKAux

theorem P6TAB.unitProof_P6TAB : P6TAB.UNIT_P6TAB := by
  refine ⟨fun Q => ⟨?_, ?_⟩, fun K _ Q => HXP6RANKAux.rank_top K Q⟩
  · rintro ⟨e, hm⟩
    have hr := HXP6TABAux.h3_roots' Q e hm
    have hp : Nat.Prime 1000003 := by norm_num
    have hc : P6TAB.Column Q 120 10 32 3840 1331 := HXP6TABAux.column Q e (by norm_num) (HXP6TABAux.h3_group_order Q e hm)
      (HXP6TABAux.order_of_roots Q e (by norm_num) hr HXP6TABAux.h3_roots_card) (HXP6TABAux.h3_clusters Q e hm) (by norm_num) (by norm_num)
    have : Fact (Nat.Prime 1000003) := ⟨hp⟩
    have h1 := HXP6RANKAux.rank_top (ZMod 1000003) Q
    rw [hc.2.1, hc.2.2.2.1, hc.2.2.2.2.2] at h1
    have h2 : Module.finrank (ZMod 1000003) (LinearMap.range (P6TAB.topBoundary (ZMod 1000003) Q)) = 2509 := Nat.add_right_cancel h1
    exact ⟨hc, hp, h2, by rw [hc.2.2.2.1]⟩
  · rintro ⟨e, hm⟩
    have hr := HXP6TABAux.h4_roots' Q e hm
    exact HXP6TABAux.column Q e (by norm_num) (HXP6TABAux.h4_order' Q e hm)
      (HXP6TABAux.order_of_roots Q e (by norm_num) hr HXP6TABAux.h4_roots_card) (HXP6TABAux.h4_clusters Q e hm) (by norm_num) (by norm_num)
