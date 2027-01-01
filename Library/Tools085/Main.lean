/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base009.Glue
public import Library.Base016.Glue
public import Mathlib.GroupTheory.Coxeter.Length

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT85

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- `g_0 = t+ = c_w = χ.prod false` and `g_(k+1) = g_k ρ_k`, where `ρ_k = χ.prod (decide (k % 2 = 1))`
(`t+ = c_w` for even `k`, `t- = c_b` for odd `k`; `c = c_b c_w = t- t+`, `t+` acting first). -/
noncomputable def gLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod false
  | k + 1 => gLev χ k * χ.prod (decide (k % 2 = 1))

/-- the root at the position `(k, t)` of the word `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)`. -/
noncomputable def posRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (gLev χ k) (simpleRoot t)

open Classical in
/-- the `t` of `blockLetters χ k` with
`posRoot cs χ k t ∉ C` (the positions of `Q` at level `k` that are not in `C`). -/
noncomputable def keptLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (k : ℕ) : List B :=
  (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∉ C))

/-- the kept letters of the levels `i, i + 1, …, j - 1`, level by level (`j - i` is natural
subtraction: the empty word when `j ≤ i`). -/
noncomputable def keptWord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : List B :=
  ((List.range' i (j - i)).map (keptLetters cs χ C)).flatten

noncomputable def keptProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  cs.wordProd (keptWord cs χ C i j)

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- natural subtraction as in `keptWord`. -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  `x ≤ y` iff some reduced word
of `y` has a subword (a `List.Sublist`) whose product is `x`.
"Proposition 1.3.4 (Subword Property). Let v = s1 · · · sr be a reduced expression. Then u ≤ v if and only if there
exists a reduced expression si1 · · · sik of u such that 1 ≤ i1 ≤ · · · ≤ ik ≤ r." -/
def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- `z` has no left descent in `I`. -/
def NoLeftDescent (cs : CoxeterSystem M W) (I : Set B) (z : W) : Prop :=
  ∀ s ∈ I, cs.length z < cs.length (cs.simple s * z)

/-- an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every cluster `C` the kept letters of
`Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` form a reduced word of `w₀` (the clusters are facets of the subword complex `Δ(Q, w₀)`). "Theorem 2.2. The subword complex ∆(cw◦(c), w◦) is
isomorphic to the c-cluster complex. The isomorphism is given by sending the letter ci of c to the negative root
−αci, and the letter wi of w◦(c) to the positive root w1 · · · wi−1(αwi)."  The fork's verdict: exact on 10 crystallographic groups, both bipartitions.  CLS's written proof covers
two-element faces only; clusters in facets: -/
def ClusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    cs.IsReduced (keptWord cs χ C 0 (χ.order + 2)) ∧
      cs.wordProd (keptWord cs χ C 0 (χ.order + 2)) = F16.longest cs Set.univ

/-- Bjorner-Brenti Cor 2.2.5: `x ≤ y ⇒ x⁻¹ ≤ y⁻¹` in the Bruhat order.
"Proposition 1.3.6. Let W be a finite Coxeter group with maximum element w0 . Then the following are equivalent:
(i) u ≤ v; (ii) u−1 ≤ v −1".  The fork's verdict: -/
def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

/-- Bjorner-Brenti Prop 2.3.4: `x ≤ y ⇔ w₀ y ≤ w₀ x`.  Source: -/
def BruhatW0 [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y ↔ bruhatLE cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x)

/-- Bjorner-Brenti Prop 2.5.1: `x ↦ x^J` is order-preserving. -/
def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

/-- a double coset `W_I x W_J`
contains at most one element of `^I W ∩ W^J`. "Proposition 2.7. Let (W, S) be a Coxeter system, and fix I, J ⊆ S. (a) Every parabolic double
coset in WI \W/WJ has a unique minimal element with respect to Bruhat order. As Bruhat order is graded by length,
this element is also the unique element of minimal length. -/
def DCosetMinUnique (cs : CoxeterSystem M W) : Prop :=
  ∀ (I J : Set B) (z z' : W), NoLeftDescent cs I z → NoRightDescent cs J z → NoLeftDescent cs I z' →
    NoRightDescent cs J z' → InDCoset cs I J z z' → z = z'

/-- Steinberg, Bourbaki Lie V par. 6 Ex. not part of the fork's check: for
every `i` the `h` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+h-1)` form a reduced word of `w₀`. -/
def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

/-- Bourbaki Lie V par. 3.3 Prop. not part of the fork's check:
`Stab_W(ω_t) = W_(S - t)`. -/
def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

private lemma range'_add (i m n : ℕ) :
    List.range' i (m + n) = List.range' i m ++ List.range' (i + m) n := by
  induction m generalizing i with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
    rfl
  | succ m ih =>
    have h0 : (m + 1) + n = (m + n) + 1 := by omega
    have h1 : i + (m + 1) = (i + 1) + m := by omega
    calc
      List.range' i ((m + 1) + n)
          = List.range' i ((m + n) + 1) := by rw [h0]
      _ = i :: List.range' (i + 1) (m + n) := rfl
      _ = i :: (List.range' (i + 1) m ++ List.range' ((i + 1) + m) n) := by rw [ih (i + 1)]
      _ = (i :: List.range' (i + 1) m) ++ List.range' (i + (m + 1)) n := by
            rw [← h1, List.cons_append]
      _ = List.range' i (m + 1) ++ List.range' (i + (m + 1)) n := rfl

private lemma blockWord_add {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m n : ℕ) :
    blockWord χ i (m + n) = blockWord χ i m ++ blockWord χ (i + m) n := by
  simp only [blockWord, range'_add, List.map_append, List.flatten_append]

private lemma keptWord_split {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    keptWord cs χ C i k = keptWord cs χ C i j ++ keptWord cs χ C j k := by
  have hsub : k - i = (j - i) + (k - j) := by omega
  have hadd : i + (j - i) = j := by omega
  unfold keptWord
  rw [hsub, range'_add, hadd, List.map_append, List.flatten_append]

private lemma flatten_keptLetters_sublist {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) :
    ∀ ns : List ℕ,
      ((ns.map (keptLetters cs χ C)).flatten).Sublist ((ns.map (blockLetters χ)).flatten)
  | [] => List.Sublist.refl []
  | _ :: ns =>
    List.Sublist.append List.filter_sublist (flatten_keptLetters_sublist cs χ C ns)

private lemma isReduced_append_iff_left_right {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {u v : List B} (h : cs.IsReduced (u ++ v)) :
    cs.IsReduced u ∧ cs.IsReduced v := by
  unfold CoxeterSystem.IsReduced at h ⊢
  rw [cs.wordProd_append, List.length_append] at h
  have hmul := cs.length_mul_le (cs.wordProd u) (cs.wordProd v)
  have hu := cs.length_wordProd_le u
  have hv := cs.length_wordProd_le v
  omega

private lemma wordProd_map_opp {B W : Type} [Group W] {M : CoxeterMatrix B} [Finite W]
    (cs : CoxeterSystem M W) (l : List B) :
    cs.wordProd (l.map (F16.opp cs Set.univ)) =
      F16.longest cs Set.univ * cs.wordProd l * F16.longest cs Set.univ := by
  have hw0 : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 :=
    F9.Glue.longest_mul_self cs
  have hopp : ∀ i : B, F16.longest cs Set.univ * cs.simple i * F16.longest cs Set.univ =
      cs.simple (F16.opp cs Set.univ i) :=
    (F9.Glue.opp_univ_spec cs).2.1
  induction l with
  | nil =>
    simp only [List.map_nil, cs.wordProd_nil, mul_one, hw0]
  | cons i ls ih =>
    simp only [List.map_cons, cs.wordProd_cons, ih, ← hopp i]
    calc
      (F16.longest cs Set.univ * cs.simple i * F16.longest cs Set.univ) *
          (F16.longest cs Set.univ * cs.wordProd ls * F16.longest cs Set.univ)
          = F16.longest cs Set.univ * cs.simple i *
              (F16.longest cs Set.univ * F16.longest cs Set.univ) *
              cs.wordProd ls * F16.longest cs Set.univ := by group
      _ = F16.longest cs Set.univ * (cs.simple i * cs.wordProd ls) *
              F16.longest cs Set.univ := by rw [hw0]; group

private lemma blockLetters_add_two {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    blockLetters χ (m + 2) = blockLetters χ m := by
  unfold blockLetters
  have hmod : (m + 2) % 2 = m % 2 := Nat.add_mod_right m 2
  rw [hmod]

private lemma map_range'_blockLetters_add_two {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i n : ℕ) :
    (List.range' (i + 2) n).map (blockLetters χ) = (List.range' i n).map (blockLetters χ) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h0 : List.range' (i + 2) (n + 1) = (i + 2) :: List.range' ((i + 2) + 1) n := rfl
    have h1 : List.range' i (n + 1) = i :: List.range' (i + 1) n := rfl
    have h2 : (i + 2) + 1 = (i + 1) + 2 := by omega
    rw [h0, h1, List.map_cons, List.map_cons, blockLetters_add_two, h2, ih (i + 1)]

private lemma blockWord_add_two {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i n : ℕ) :
    blockWord χ (i + 2) n = blockWord χ i n := by
  unfold blockWord
  rw [map_range'_blockLetters_add_two]

private lemma conj_blockWord_zero {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN3 : SteinbergWord cs χ) (j : ℕ) :
    F16.longest cs Set.univ * cs.wordProd (blockWord χ 0 j) * F16.longest cs Set.univ =
        cs.wordProd (blockWord χ (χ.order + 2) j) ∧
      (blockWord χ 0 j).length = (blockWord χ (χ.order + 2) j).length := by
  let w0 := F16.longest cs Set.univ
  have hw0 : w0 * w0 = 1 := F9.Glue.longest_mul_self cs
  have hsplit1 : blockWord χ 0 (j + χ.order) = blockWord χ 0 j ++ blockWord χ j χ.order := by
    simpa only [Nat.zero_add] using blockWord_add χ 0 j χ.order
  have hsplit2 : blockWord χ 0 (j + χ.order) = blockWord χ 0 χ.order ++ blockWord χ χ.order j := by
    have hcomm : j + χ.order = χ.order + j := Nat.add_comm j χ.order
    rw [hcomm]
    simpa only [Nat.zero_add] using blockWord_add χ 0 χ.order j
  constructor
  · have hp1 : cs.wordProd (blockWord χ 0 (j + χ.order)) =
        cs.wordProd (blockWord χ 0 j) * w0 := by
      rw [hsplit1, cs.wordProd_append, (hN3 j).2]
    have hp2 : cs.wordProd (blockWord χ 0 (j + χ.order)) =
        w0 * cs.wordProd (blockWord χ χ.order j) := by
      rw [hsplit2, cs.wordProd_append, (hN3 0).2]
    have heq : cs.wordProd (blockWord χ 0 j) * w0 = w0 * cs.wordProd (blockWord χ χ.order j) :=
      hp1.symm.trans hp2
    rw [blockWord_add_two χ χ.order j]
    calc
      w0 * cs.wordProd (blockWord χ 0 j) * w0
          = w0 * (cs.wordProd (blockWord χ 0 j) * w0) := by group
      _ = (w0 * w0) * cs.wordProd (blockWord χ χ.order j) := by rw [heq]; group
      _ = cs.wordProd (blockWord χ χ.order j) := by rw [hw0, one_mul]
  · have hl_j : (blockWord χ j χ.order).length = cs.length w0 := by
      have hr := (hN3 j).1
      unfold CoxeterSystem.IsReduced at hr
      rw [← hr, (hN3 j).2]
    have hl_0 : (blockWord χ 0 χ.order).length = cs.length w0 := by
      have hr := (hN3 0).1
      unfold CoxeterSystem.IsReduced at hr
      rw [← hr, (hN3 0).2]
    have hlen1 : (blockWord χ 0 (j + χ.order)).length =
        (blockWord χ 0 j).length + cs.length w0 := by
      rw [hsplit1, List.length_append, hl_j]
    have hlen2 : (blockWord χ 0 (j + χ.order)).length =
        cs.length w0 + (blockWord χ χ.order j).length := by
      rw [hsplit2, List.length_append, hl_0]
    rw [blockWord_add_two χ χ.order j]
    omega

section Interval

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `u ≤ M` for ANY finite set `C` and `k ≤ j + h`.  Hand proof: `CoxeterSystem.IsReduced.take`) with product `rhoProd cs χ j k`.  For `k ≤ j` both sides are
`1` (empty words). -/
theorem kept_le_rho [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN3 : SteinbergWord cs χ) (C : Finset (B →₀ ℝ)) {j k : ℕ} (hk : k ≤ j + χ.order) :
    bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k) := by
  have hord : χ.order = (k - j) + (χ.order - (k - j)) := by omega
  have hfull := (hN3 j).1
  rw [hord, blockWord_add] at hfull
  have hred : cs.IsReduced (blockWord χ j (k - j)) :=
    (isReduced_append_iff_left_right cs hfull).1
  exact ⟨blockWord χ j (k - j), keptWord cs χ C j k, hred, rfl,
    flatten_keptLetters_sublist cs χ C (List.range' j (k - j)), rfl⟩

/-- `L ≤ u` for a cluster `C`, `j + 2 ≤ k ≤ j + h` and `k ≤ h + 2`.  Let `a, u, b` be the products of the kept words of the levels `[0, j)`, `[j, k)`,
`[k, h + 2)`:  Then `u⁻¹ w₀ = b ψ(a)` with `ψ(a) = w₀ a w₀` (`u b ψ(a) = a⁻¹ (a u b) ψ(a) = w₀`).  Put `ws := blockWord χ k (h + 2 - k) ++ (blockWord χ 0 j).map ψ` and
`ws' := keptWord cs χ C k (h + 2) ++ (keptWord cs χ C 0 j).map ψ`: `ws'` is a sublist of `ws`, with product `u⁻¹ w₀`; `h` consecutive
blocks have `l(w₀)` letters and `L` is reduced; so `ws` is
reduced. -/
theorem rho_le_kept [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hN1 : ClusterIsFacet cs χ) (hN3 : SteinbergWord cs χ) (hInv : BruhatInv cs) (hW0 : BruhatW0 cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {j k : ℕ} (h2 : j + 2 ≤ k) (hk : k ≤ j + χ.order)
    (htop : k ≤ χ.order + 2) :
    bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ C j k) := by
  let _ := hk
  let w0 : W := F16.longest cs Set.univ
  let psi : B → B := F16.opp cs Set.univ
  let h : ℕ := χ.order
  have hw0_sq : w0 * w0 = 1 := F9.Glue.longest_mul_self cs
  have hw0_inv : w0⁻¹ = w0 := F9.Glue.longest_inv cs
  let L : W := rhoProd cs χ (j + 2) k
  let a : W := keptProd cs χ C 0 j
  let u : W := keptProd cs χ C j k
  let b : W := keptProd cs χ C k (h + 2)
  let ws : List B := blockWord χ k (h + 2 - k) ++ (blockWord χ 0 j).map psi
  let ws' : List B := keptWord cs χ C k (h + 2) ++ (keptWord cs χ C 0 j).map psi
  have hsub : ws'.Sublist ws := by
    refine List.Sublist.append
      (flatten_keptLetters_sublist cs χ C (List.range' k (h + 2 - k))) ?_
    exact List.Sublist.map psi (flatten_keptLetters_sublist cs χ C (List.range' 0 j))
  have haub : a * u * b = w0 := by
    have hkw1 := keptWord_split cs χ C (Nat.zero_le j) (by omega : j ≤ h + 2)
    have hkw2 := keptWord_split cs χ C (by omega : j ≤ k) htop
    have hprod := (hN1 C hC).2
    change cs.wordProd (keptWord cs χ C 0 (h + 2)) = w0 at hprod
    rw [hkw1, hkw2, cs.wordProd_append, cs.wordProd_append] at hprod
    simpa only [a, u, b, keptProd, mul_assoc] using hprod
  have hws'_prod : cs.wordProd ws' = u⁻¹ * w0 := by
    dsimp only [ws']
    rw [cs.wordProd_append, wordProd_map_opp]
    change b * (w0 * a * w0) = u⁻¹ * w0
    calc
      b * (w0 * a * w0)
          = u⁻¹ * a⁻¹ * (a * u * b) * w0 * a * w0 := by group
      _ = u⁻¹ * a⁻¹ * (w0 * w0) * a * w0 := by rw [haub]; group
      _ = u⁻¹ * w0 := by rw [hw0_sq]; group
  obtain ⟨hconj_prod, hconj_len⟩ := conj_blockWord_zero cs χ hN3 j
  have htail_eq : blockWord χ k ((h + 2 - k) + j) =
      blockWord χ k (h + 2 - k) ++ blockWord χ (h + 2) j := by
    have hkadd : k + (h + 2 - k) = h + 2 := by omega
    rw [blockWord_add, hkadd]
  have hws_eq_tail : cs.wordProd ws = cs.wordProd (blockWord χ k ((h + 2 - k) + j)) := by
    dsimp only [ws, psi]
    rw [cs.wordProd_append, wordProd_map_opp, hconj_prod, htail_eq, cs.wordProd_append]
  have hws_len_tail : ws.length = (blockWord χ k ((h + 2 - k) + j)).length := by
    dsimp only [ws]
    rw [List.length_append, List.length_map, hconj_len, htail_eq, List.length_append]
  have hsplit_j2 : blockWord χ (j + 2) h =
      blockWord χ (j + 2) (k - (j + 2)) ++ blockWord χ k ((h + 2 - k) + j) := by
    have harith1 : h = (k - (j + 2)) + ((h + 2 - k) + j) := by omega
    have harith2 : (j + 2) + (k - (j + 2)) = k := by omega
    conv_lhs => rw [harith1]
    rw [blockWord_add, harith2]
  have hL_ws : L * cs.wordProd ws = w0 := by
    have hp := (hN3 (j + 2)).2
    change cs.wordProd (blockWord χ (j + 2) h) = w0 at hp
    rw [hsplit_j2, cs.wordProd_append, ← hws_eq_tail] at hp
    exact hp
  have hws_prod : cs.wordProd ws = L⁻¹ * w0 := by
    calc
      cs.wordProd ws = L⁻¹ * (L * cs.wordProd ws) := by group
      _ = L⁻¹ * w0 := by rw [hL_ws]
  have hws_red : cs.IsReduced ws := by
    unfold CoxeterSystem.IsReduced
    have hr_j2 := (hN3 (j + 2)).1
    change cs.IsReduced (blockWord χ (j + 2) h) at hr_j2
    have hL_red : cs.IsReduced (blockWord χ (j + 2) (k - (j + 2))) := by
      rw [hsplit_j2] at hr_j2
      exact (isReduced_append_iff_left_right cs hr_j2).1
    unfold CoxeterSystem.IsReduced at hL_red
    have hL_len : cs.length L = (blockWord χ (j + 2) (k - (j + 2))).length := hL_red
    have hw0_len : cs.length w0 = cs.length L + ws.length := by
      have hr_eq : cs.length (cs.wordProd (blockWord χ (j + 2) h)) =
          (blockWord χ (j + 2) h).length := (hN3 (j + 2)).1
      rw [(hN3 (j + 2)).2] at hr_eq
      change cs.length w0 = (blockWord χ (j + 2) h).length at hr_eq
      rw [hr_eq, hsplit_j2, List.length_append, ← hL_len, ← hws_len_tail]
    have hinv_eq : (L⁻¹ * w0)⁻¹ = w0 * L := by
      rw [mul_inv_rev, inv_inv, hw0_inv]
    have hlen_L : cs.length (w0 * L) + cs.length L = cs.length w0 :=
      (F9.Glue.longest_univ_spec cs).1 L
    have hlen_inv : cs.length (L⁻¹ * w0) = cs.length (w0 * L) := by
      rw [← cs.length_inv (L⁻¹ * w0), hinv_eq]
    rw [hws_prod, hlen_inv]
    omega
  have hbru1 : bruhatLE cs (u⁻¹ * w0) (L⁻¹ * w0) :=
    ⟨ws, ws', hws_red, hws_prod, hsub, hws'_prod⟩
  have hbru2 : bruhatLE cs (w0 * u) (w0 * L) := by
    have hinv_u : (u⁻¹ * w0)⁻¹ = w0 * u := by rw [mul_inv_rev, inv_inv, hw0_inv]
    have hinv_L : (L⁻¹ * w0)⁻¹ = w0 * L := by rw [mul_inv_rev, inv_inv, hw0_inv]
    simpa only [hinv_u, hinv_L] using hInv (u⁻¹ * w0) (L⁻¹ * w0) hbru1
  exact (hW0 L u).mpr hbru2

end Interval

end HXT85
