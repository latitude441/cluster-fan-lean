/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base018.Main
public import Library.Base045.Main
public import Library.Base045.Fibre

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Flat

open F45

/-- equality of two doubly-sigma points gives equality of the index pairs and heterogeneous equality of the
payloads. -/
theorem aux_eq {r : ℕ} {s : Fin r → ℕ} {V : ∀ j, Fin (s j) → Type*} [∀ j k, LinearOrder (V j k)]
    {a a' : Fin r} (b : Fin (s a)) (b' : Fin (s a')) (y : V a b) (y' : V a' b')
    (h : (toLex (⟨a, toLex (⟨b, y⟩ : Σ k, V a k)⟩ : Σ j, Σₗ k, V j k) : Σₗ j, Σₗ k, V j k) =
      toLex (⟨a', toLex (⟨b', y'⟩ : Σ k, V a' k)⟩ : Σ j, Σₗ k, V j k)) :
    (⟨a, b⟩ : Σ j, Fin (s j)) = ⟨a', b'⟩ ∧ HEq y y' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (toLex_inj.1 h)
  subst h1
  have h3 := toLex_inj.1 (eq_of_heq h2)
  obtain ⟨h4, h5⟩ := Sigma.mk.inj_iff.1 h3
  subst h4
  exact ⟨rfl, h5⟩

/-- the flat join over `e : Fin r' ≃ Σ j, Fin (s j)` maps onto the join of joins by
`U (m, x) = ((e m).1, ((e m).2, x))`, a bijection of vertex sets with faces iff. -/
theorem joinF_unflatten {r r' : ℕ} {s : Fin r → ℕ} {V : ∀ j, Fin (s j) → Type*} [∀ j k, LinearOrder (V j k)]
    (X : ∀ j k, Finset (Finset (V j k))) (hX : ∀ j k, IsComplex (X j k)) (e : Fin r' ≃ Σ j, Fin (s j)) :
    ∃ U : (Σₗ m, V (e m).1 (e m).2) → Σₗ j, Σₗ k, V j k,
      (∀ (m : Fin r') (x : V (e m).1 (e m).2),
        U (toLex (⟨m, x⟩ : Σ m, V (e m).1 (e m).2)) =
          toLex (⟨(e m).1, toLex (⟨(e m).2, x⟩ : Σ k, V (e m).1 k)⟩ : Σ j, Σₗ k, V j k)) ∧
      Set.BijOn U ↑(verts (joinF fun m => X (e m).1 (e m).2)) ↑(verts (joinF fun j => joinF (X j))) ∧
      ∀ t ⊆ verts (joinF fun m => X (e m).1 (e m).2),
        t ∈ joinF (fun m => X (e m).1 (e m).2) ↔ t.image U ∈ joinF fun j => joinF (X j) := by
  have hXe : ∀ m, IsComplex (X (e m).1 (e m).2) := fun m => hX _ _
  have hXj : ∀ j, IsComplex (joinF (X j)) := fun j => F18.joinF_isComplex _ (hX j)
  obtain ⟨U, hU⟩ : ∃ U : (Σₗ m, V (e m).1 (e m).2) → Σₗ j, Σₗ k, V j k,
      ∀ (m : Fin r') (x : V (e m).1 (e m).2),
        U (toLex (⟨m, x⟩ : Σ m, V (e m).1 (e m).2)) =
          toLex (⟨(e m).1, toLex (⟨(e m).2, x⟩ : Σ k, V (e m).1 k)⟩ : Σ j, Σₗ k, V j k) :=
    ⟨fun x => toLex (⟨(e (ofLex x).1).1, toLex (⟨(e (ofLex x).1).2, (ofLex x).2⟩ : Σ k, V (e (ofLex x).1).1 k)⟩ :
      Σ j, Σₗ k, V j k), fun _ _ => rfl⟩
  have hinj : ∀ x y, U x = U y → x = y := by
    intro x y hxy
    obtain ⟨m, v, rfl⟩ := Fibre.exists_eq_toLex x
    obtain ⟨m', v', rfl⟩ := Fibre.exists_eq_toLex y
    rw [hU, hU] at hxy
    obtain ⟨h1, h2⟩ := aux_eq _ _ _ _ hxy
    have hm : m = m' := e.injective h1
    subst hm
    rw [eq_of_heq h2]
  -- the fibres of the image
  have hfib : ∀ (t : Finset (Σₗ m, V (e m).1 (e m).2)) (m : Fin r'),
      Fibre.fib (e m).2 (Fibre.fib (e m).1 (t.image U)) = Fibre.fib m t := by
    intro t m
    ext v
    rw [Fibre.mem_fib, Fibre.mem_fib, Fibre.mem_fib, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxv⟩
      obtain ⟨m', y, rfl⟩ := Fibre.exists_eq_toLex x
      rw [hU] at hxv
      obtain ⟨h1, h2⟩ := aux_eq _ _ _ _ hxv
      have hm : m' = m := e.injective h1
      subst hm
      rw [← eq_of_heq h2]
      exact hx
    · intro hv
      exact ⟨_, hv, hU m v⟩
  refine ⟨U, hU, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨m, v, rfl⟩ := Fibre.exists_eq_toLex x
    have hv : v ∈ verts (X (e m).1 (e m).2) := (F18.mem_verts_joinF _ hXe m v).1 hx
    rw [Finset.mem_coe, hU]
    refine (F18.mem_verts_joinF (fun j => joinF (X j)) hXj (e m).1 _).2 ?_
    exact (F18.mem_verts_joinF (X (e m).1) (hX (e m).1) (e m).2 v).2 hv
  · intro x _ y _ hxy
    exact hinj x y hxy
  · intro y hy
    rw [Finset.mem_coe] at hy
    obtain ⟨j, w, rfl⟩ := Fibre.exists_eq_toLex y
    obtain ⟨k, v, rfl⟩ := Fibre.exists_eq_toLex w
    have hw : toLex (⟨k, v⟩ : Σ k, V j k) ∈ verts (joinF (X j)) := (F18.mem_verts_joinF _ hXj j _).1 hy
    have hv : v ∈ verts (X j k) := (F18.mem_verts_joinF (X j) (hX j) k v).1 hw
    have key : ∀ p : Σ j, Fin (s j), ∀ v : V p.1 p.2, v ∈ verts (X p.1 p.2) →
        ∃ x ∈ verts (joinF fun m => X (e m).1 (e m).2),
          U x = toLex (⟨p.1, toLex (⟨p.2, v⟩ : Σ k, V p.1 k)⟩ : Σ j, Σₗ k, V j k) := by
      intro p v hv
      obtain ⟨m, rfl⟩ := e.surjective p
      exact ⟨toLex (⟨m, v⟩ : Σ m, V (e m).1 (e m).2), (F18.mem_verts_joinF _ hXe m v).2 hv, hU m v⟩
    exact key ⟨j, k⟩ v hv
  · intro t _
    rw [Fibre.mem_joinF_iff_fib, Fibre.mem_joinF_iff_fib]
    have h1 : (∀ j, Fibre.fib j (t.image U) ∈ joinF (X j)) ↔
        ∀ j k, Fibre.fib k (Fibre.fib j (t.image U)) ∈ X j k := by
      refine forall_congr' fun j => ?_
      rw [Fibre.mem_joinF_iff_fib]
    rw [h1]
    let P : (Σ j, Fin (s j)) → Prop := fun p => Fibre.fib p.2 (Fibre.fib p.1 (t.image U)) ∈ X p.1 p.2
    have h2 : (∀ j k, Fibre.fib k (Fibre.fib j (t.image U)) ∈ X j k) ↔ ∀ p, P p :=
      ⟨fun h p => h p.1 p.2, fun h j k => h ⟨j, k⟩⟩
    rw [h2]
    constructor
    · intro h p
      obtain ⟨m, rfl⟩ := e.surjective p
      show Fibre.fib (e m).2 (Fibre.fib (e m).1 (t.image U)) ∈ X (e m).1 (e m).2
      rw [hfib]
      exact h m
    · intro h m
      have h' := h (e m)
      change Fibre.fib (e m).2 (Fibre.fib (e m).1 (t.image U)) ∈ X (e m).1 (e m).2 at h'
      rwa [hfib] at h'

end Flat

end F61
