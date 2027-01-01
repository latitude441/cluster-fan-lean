/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabend

@[expose] public section

/-!
# The Ginzburg algebra of a quiver without oriented circles is complete in each degree

The hand proof and the fidelity statement are steps (1) and (2) in the comment of `GINZHAT.stab_quotient_completion` (module `ClusterFan.Completion`).
`Gm Q` is the path algebra of the Ginzburg quiver, `Gr Q` its grading (arrows in degree 0, opposite arrows in degree -1, loops in degree -2), `dG Q` its differential, with the
potential 0; `TWGEN.NOC Q` says that each path of `Q` from a node to itself has length 0. The theorem fails for a quiver with one loop: `GINZHAT.Plant.not_complete`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GINZHAT
open TauCeti TauCeti.PathAlgebra SIMPLES

section Height
variable {Q : Type} [Quiver.{0} Q] [Fintype Q]

/-- a path without a repeated node: in a quiver without oriented circles each path has fewer arrows than there are nodes -/
theorem path_bound (hQ : TWGEN.NOC Q) : ∀ {u v : Q} (p : _root_.Quiver.Path u v), ∃ S : Finset Q, S.card = p.length + 1 ∧ ∀ w ∈ S, Nonempty (_root_.Quiver.Path w v) ∧ Nonempty (_root_.Quiver.Path u w) := by
  classical
  intro u v p
  induction p with
  | nil => exact ⟨{u}, by simp, fun w hw => by rw [Finset.mem_singleton] at hw; subst hw; exact ⟨⟨.nil⟩, ⟨.nil⟩⟩⟩
  | @cons b c p e ih =>
    obtain ⟨S, h1, h2⟩ := ih
    have hc : c ∉ S := fun hc => by
      obtain ⟨⟨r⟩, -⟩ := h2 c hc
      have := hQ c (r.cons e)
      simp at this
    refine ⟨insert c S, by rw [Finset.card_insert_of_notMem hc, h1]; rfl, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨⟨.nil⟩, ⟨p.cons e⟩⟩
    · obtain ⟨⟨r⟩, h3⟩ := h2 w hw
      exact ⟨⟨r.cons e⟩, h3⟩

theorem path_lt (hQ : TWGEN.NOC Q) {u v : Q} (p : _root_.Quiver.Path u v) : p.length < Fintype.card Q := by
  obtain ⟨S, h1, -⟩ := path_bound hQ p
  have := S.card_le_univ; omega

/-- a height on the nodes: the largest number of arrows of a path that ends at the node -/
theorem height (hQ : TWGEN.NOC Q) : ∃ r : Q → ℤ, (∀ v, 0 ≤ r v ∧ r v + 1 ≤ Fintype.card Q) ∧ ∀ (i j : Q) (_ : i ⟶ j), r i + 1 ≤ r j := by
  let T : Q → Set ℕ := fun v => {n | ∃ (u : Q) (p : _root_.Quiver.Path u v), p.length = n}
  have hb : ∀ v, BddAbove (T v) := fun v => ⟨Fintype.card Q, by rintro _ ⟨u, p, rfl⟩; exact (path_lt hQ p).le⟩
  have hne : ∀ v, (T v).Nonempty := fun v => ⟨0, v, .nil, rfl⟩
  refine ⟨fun v => (sSup (T v) : ℕ), fun v => ⟨by positivity, ?_⟩, fun i j e => ?_⟩
  · obtain ⟨u, p, h⟩ := Nat.sSup_mem (hne v) (hb v)
    have := path_lt hQ p
    rw [h] at this
    show ((sSup (T v) : ℕ) : ℤ) + 1 ≤ _
    exact_mod_cast this
  · obtain ⟨u, p, h⟩ := Nat.sSup_mem (hne i) (hb i)
    have h1 : p.length + 1 ∈ T j := ⟨u, p.cons e, rfl⟩
    have h2 := le_csSup (hb j) h1
    rw [h] at h2
    show ((sSup (T i) : ℕ) : ℤ) + 1 ≤ ((sSup (T j) : ℕ) : ℤ)
    exact_mod_cast h2

end Height

section Quiver
attribute [local implicit_reducible] GinzburgQuiver
variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- **The length of a path is bounded by its degree.** In the Ginzburg quiver of a quiver with `n` nodes and no oriented circle, a path of degree `p ≤ 0` has at most
`n (1 - p)` arrows. -/
theorem length_le (hQ : TWGEN.NOC Q) {i j : GinzburgQuiver Q} (p : _root_.Quiver.Path i j) :
    (p.length : ℤ) ≤ Fintype.card Q * (1 - p.addWeight (ginzburgThreeDegree (Q := Q))) := by
  obtain ⟨r, h1, h2⟩ := height hQ
  have key : ∀ {i j : GinzburgQuiver Q} (p : _root_.Quiver.Path i j), (p.length : ℤ) ≤ r j - r i - Fintype.card Q * p.addWeight (ginzburgThreeDegree (Q := Q)) := by
    intro i j p
    induction p with
    | nil => simp
    | @cons b c p e ih =>
      have hn : (0 : ℤ) < Fintype.card Q := by exact_mod_cast (Fintype.card_pos_iff (α := Q)).2 ⟨i⟩
      rw [_root_.Quiver.Path.length_cons, _root_.Quiver.Path.addWeight_cons]
      push_cast
      have h3 : (1 : ℤ) ≤ r c - r b - Fintype.card Q * ginzburgThreeDegree (Q := Q) e := by
        rcases e with (a | a) | i
        · have h4 := h2 b c a
          have h5 : ginzburgThreeDegree (Q := Q) (GinzburgHom.double (Sum.inl a)) = 0 := ginzburgThreeDegree_double_inl a
          rw [h5]; omega
        · have h5 : ginzburgThreeDegree (Q := Q) (GinzburgHom.double (Sum.inr a)) = -1 := ginzburgThreeDegree_double_inr a
          have h7 := (h1 b).2
          have h8 := (h1 c).1
          rw [h5]; omega
        · have h5 := ginzburgThreeDegree_loop (Q := Q) b
          erw [h5]; omega
      linarith
  have h3 := key p
  have h4 := (h1 i).1
  have h5 := (h1 j).2
  linarith

/-- **In each degree the powers of the arrow ideal are 0 from some power on.** For a finite quiver without oriented circles, an element of degree `p` of the Ginzburg
algebra that is in the `N`-th power of the arrow ideal is 0, if `N > n (1 - p)`, `n` the number of the nodes. -/
theorem pow_zero (hQ : TWGEN.NOC Q) (p : ℤ) {N : ℕ} (hN : Fintype.card Q * (1 - p) < N) {x : Gm Q} (hx : x ∈ Gr Q p) (h : x ∈ arrowIdeal ℂ (GinzburgQuiver Q) ^ N) : x = 0 := by
  rw [mem_arrowIdeal_pow] at h
  have h1 := mem_gradeBy_iff.1 hx
  have h2 := mem_pathSpan_iff.1 h
  refine (pathAlgebraBasis ℂ (GinzburgQuiver Q)).repr.injective (Finsupp.ext fun γ => ?_)
  rw [map_zero, Finsupp.zero_apply]
  by_contra hγ
  have h3 := h1 γ (Finsupp.mem_support_iff.2 hγ)
  have h4 := h2 γ hγ
  have h5 := length_le hQ γ.2.2
  rw [h3] at h5
  have : (N : ℤ) ≤ γ.2.2.length := by exact_mod_cast h4
  omega

/-- **The complete Ginzburg algebra.** `(A, 𝒜, d)` with the map `ι` from the Ginzburg algebra and the filtration `F` is the completion of the Ginzburg algebra `G` for the
powers of the arrow ideal `m`, in the category of graded algebras (Keller and Yang, Derived equivalences from mutations of quivers with potential, Section 2.6):
`ι` is a map of dg algebras, `F` is a decreasing filtration by two-sided ideals, `d` is continuous in each degree, `ι` induces in each degree `p` an isomorphism
`G^p / (G^p ∩ m^n) ≅ A^p / (A^p ∩ F^n)` for each `n`, and each `A^p` is separated and complete. So `A^p` is the limit of the spaces `G^p / (G^p ∩ m^n)`. -/
structure IsCompletion {A : Type} [Ring A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A) (d : A →ₗ[ℂ] A) (ι : Gm Q →ₐ[ℂ] A) (F : ℕ → Submodule ℂ A) : Prop where
  map_deg : ∀ p x, x ∈ Gr Q p → ι x ∈ 𝒜 p
  map_d : ∀ x, ι (dG Q x) = d (ι x)
  anti : Antitone F
  left : ∀ n a x, x ∈ F n → a * x ∈ F n
  right : ∀ n a x, x ∈ F n → x * a ∈ F n
  cont : ∀ p n, ∃ m, ∀ x ∈ 𝒜 p, x ∈ F m → d x ∈ F n
  inj : ∀ n x, ι x ∈ F n ↔ x ∈ arrowIdeal ℂ (GinzburgQuiver Q) ^ n
  dense : ∀ p n, ∀ a ∈ 𝒜 p, ∃ x ∈ Gr Q p, a - ι x ∈ F n
  sep : ∀ p, ∀ a ∈ 𝒜 p, (∀ n, a ∈ F n) → a = 0
  complete : ∀ p (a : ℕ → A), (∀ n, a n ∈ 𝒜 p) → (∀ n, a (n + 1) - a n ∈ F n) → ∃ b ∈ 𝒜 p, ∀ n, b - a n ∈ F n

/-- **The Ginzburg algebra of a finite quiver without oriented circles is its own completion.** -/
theorem self_completion (hQ : TWGEN.NOC Q) : IsCompletion (Gr Q) (dG Q) (AlgHom.id ℂ (Gm Q)) fun n => (pathSpan ℂ (GinzburgQuiver Q) n) where
  map_deg _ _ hx := hx
  map_d _ := rfl
  anti _ _ h := pathSpan_le_pathSpan h
  left n a x hx := by simpa using mul_mem_pathSpan (mem_pathSpan_zero a) hx
  right n a x hx := by simpa using mul_mem_pathSpan hx (mem_pathSpan_zero a)
  cont p n := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (Fintype.card Q : ℤ) * (1 - p) < N := ⟨((Fintype.card Q : ℤ) * (1 - p)).toNat + 1, by omega⟩
    refine ⟨N, fun x hx h => ?_⟩
    rw [pow_zero hQ p (by omega) hx (mem_arrowIdeal_pow.2 h), map_zero]
    exact Submodule.zero_mem _
  inj n x := mem_arrowIdeal_pow.symm
  dense p n a ha := ⟨a, ha, by simp⟩
  sep p a ha h := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (Fintype.card Q : ℤ) * (1 - p) < N := ⟨((Fintype.card Q : ℤ) * (1 - p)).toNat + 1, by omega⟩
    exact pow_zero hQ p (N := N) (by omega) ha (mem_arrowIdeal_pow.2 (h N))
  complete p a ha h := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (Fintype.card Q : ℤ) * (1 - p) < N := ⟨((Fintype.card Q : ℤ) * (1 - p)).toNat + 1, by omega⟩
    have h1 : ∀ n, N ≤ n → a n = a N := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        rw [← ih, ← sub_eq_zero]
        exact pow_zero hQ p (N := n) (lt_of_lt_of_le hN (by exact_mod_cast hn)) (Submodule.sub_mem _ (ha _) (ha _)) (mem_arrowIdeal_pow.2 (h n))
    refine ⟨a N, ha N, fun n => ?_⟩
    have h2 : ∀ k, a (n + k) - a n ∈ pathSpan ℂ (GinzburgQuiver Q) n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := Submodule.add_mem _ (pathSpan_le_pathSpan (Nat.le_add_right n k) (h (n + k))) ih
        simpa [add_assoc] using this
    rcases le_total N n with hn | hn
    · rw [h1 n hn, sub_self]; exact Submodule.zero_mem _
    · have := h2 (N - n)
      rwa [Nat.add_sub_cancel' hn] at this

/-- **The completion changes nothing.** For a finite quiver without oriented circles the map from the Ginzburg algebra to the complete Ginzburg algebra is bijective,
and it maps the elements of degree `p` onto the elements of degree `p`. -/
theorem completion_bij (hQ : TWGEN.NOC Q) {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} {ι : Gm Q →ₐ[ℂ] A} {F : ℕ → Submodule ℂ A}
    (h : IsCompletion 𝒜 d ι F) : Function.Bijective ι ∧ ∀ p a, a ∈ 𝒜 p ↔ ∃ x ∈ Gr Q p, ι x = a := by
  have h0 : ∀ p, ∃ N : ℕ, ∀ a ∈ 𝒜 p, a ∈ F N → a = 0 := by
    intro p
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (Fintype.card Q : ℤ) * (1 - p) < N := ⟨((Fintype.card Q : ℤ) * (1 - p)).toNat + 1, by omega⟩
    refine ⟨N, fun a ha haN => h.sep p a ha fun n => ?_⟩
    rcases le_total n N with hn | hn
    · exact h.anti hn haN
    · obtain ⟨x, hx, h1⟩ := h.dense p n a ha
      have h2 : ι x ∈ F N := by
        have := Submodule.sub_mem _ haN (h.anti hn h1)
        rwa [sub_sub_cancel] at this
      have h3 : x = 0 := pow_zero hQ p (N := N) (by omega) hx ((h.inj N x).1 h2)
      rwa [h3, map_zero, sub_zero] at h1
  have h1 : ∀ p, ∀ a ∈ 𝒜 p, ∃ x ∈ Gr Q p, ι x = a := by
    intro p a ha
    obtain ⟨N, hN⟩ := h0 p
    obtain ⟨x, hx, h2⟩ := h.dense p N a ha
    exact ⟨x, hx, (sub_eq_zero.1 (hN _ (Submodule.sub_mem _ ha (h.map_deg p x hx)) h2)).symm⟩
  have h2 : ∀ p, ∀ x ∈ Gr Q p, ι x = 0 → x = 0 := by
    intro p x hx hx0
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (Fintype.card Q : ℤ) * (1 - p) < N := ⟨((Fintype.card Q : ℤ) * (1 - p)).toNat + 1, by omega⟩
    refine pow_zero hQ p (N := N) (by omega) hx ((h.inj N x).1 ?_)
    rw [hx0]; exact Submodule.zero_mem _
  refine ⟨⟨(injective_iff_map_eq_zero ι).2 fun x hx => ?_, fun a => ?_⟩, fun p a => ⟨h1 p a, ?_⟩⟩
  · classical
    have h3 : ∀ p, (DirectSum.decompose (Gr Q) x p : Gm Q) = 0 := by
      intro p
      refine h2 p _ (SetLike.coe_mem _) ?_
      have h4 : (DirectSum.decompose 𝒜 (ι x) p : A) = ι (DirectSum.decompose (Gr Q) x p : Gm Q) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose (Gr Q) x, map_sum, DirectSum.decompose_sum]
        rw [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
        rw [Finset.sum_eq_single p]
        · exact DirectSum.decompose_of_mem_same 𝒜 (h.map_deg p _ (SetLike.coe_mem _))
        · exact fun q _ hq => DirectSum.decompose_of_mem_ne 𝒜 (h.map_deg q _ (SetLike.coe_mem _)) hq
        · intro hp
          rw [DFinsupp.notMem_support_iff.1 hp]; simp
      rw [← h4, hx]; simp
    rw [← DirectSum.sum_support_decompose (Gr Q) x]
    exact Finset.sum_eq_zero fun p _ => h3 p
  · classical
    choose f hf hf' using h1
    refine ⟨∑ p ∈ (DirectSum.decompose 𝒜 a).support, f p _ (SetLike.coe_mem (DirectSum.decompose 𝒜 a p)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact Finset.sum_congr rfl fun p _ => hf' p _ _
  · rintro ⟨x, hx, rfl⟩; exact h.map_deg p x hx

end Quiver
end GINZHAT
