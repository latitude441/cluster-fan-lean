/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P71

open F1 Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of monomials `x^a` of degree `d` with support a face of `Δ` and `a ∘ φ = a`. -/
noncomputable def fixedMonomials (Δ : Finset (Finset V)) (φ : Equiv.Perm V) (d : ℕ) : ℕ :=
  Set.ncard {a : V → ℕ | (Finset.univ.filter fun v => a v ≠ 0) ∈ Δ ∧ ∑ v, a v = d ∧ ∀ v, a (φ v) = a v}

/-- The orbit of `v` under `φ`. -/
noncomputable def orbitOf (φ : Equiv.Perm V) (v : V) : Finset V :=
  Finset.univ.filter fun u => ∃ k : ℕ, (φ ^ k) v = u

/-- `t^k / (1 - t^k)` as the power series `∑_{n ≥ 1, k ∣ n} t^n`. -/
noncomputable def geomTail (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if 0 < n ∧ k ∣ n then 1 else 0

/-- Proposition 7.1: the graded count of fixed monomials is the sum over the `φ`-stable faces of the product over the orbits. -/
def UNIT_P5P71 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Δ : Finset (Finset V)) (φ : Equiv.Perm V),
    IsComplex Δ → (∀ s ∈ Δ, s.image φ ∈ Δ) →
      PowerSeries.mk (fun d => (fixedMonomials Δ φ d : ℤ)) =
        ∑ σ ∈ Δ.filter (fun σ => σ.image φ = σ), ∏ O ∈ σ.image (orbitOf φ), geomTail O.card

end P5P71

namespace HXP5P71Aux

open P5P71

variable {V : Type} [Fintype V]

theorem mem_orbit_sameCycle (φ : Equiv.Perm V) (x y : V) :
    y ∈ orbitOf φ x ↔ φ.SameCycle x y := by
  classical
  simp only [orbitOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact (Equiv.Perm.SameCycle.refl φ x).pow_right
  · exact Equiv.Perm.SameCycle.exists_nat_pow_eq

theorem mem_own_orbit (φ : Equiv.Perm V) (v : V) : v ∈ orbitOf φ v :=
  (mem_orbit_sameCycle φ v v).2 (Equiv.Perm.SameCycle.refl φ v)

theorem orbit_eq_iff_mem (φ : Equiv.Perm V) (x y : V) :
    orbitOf φ x = orbitOf φ y ↔ x ∈ orbitOf φ y := by
  constructor
  · intro h
    rw [← h]
    exact mem_own_orbit φ x
  · intro h
    have hyx := (mem_orbit_sameCycle φ y x).1 h
    ext z
    rw [mem_orbit_sameCycle, mem_orbit_sameCycle]
    exact ⟨hyx.trans, hyx.symm.trans⟩

theorem orbit_apply (φ : Equiv.Perm V) (v : V) : orbitOf φ (φ v) = orbitOf φ v :=
  (orbit_eq_iff_mem φ _ _).2 <| (mem_orbit_sameCycle φ _ _).2
    (Equiv.Perm.SameCycle.refl φ v).apply_right

theorem holds_on_orbit (φ : Equiv.Perm V) {x y : V} {P : V → Prop}
    (hy : y ∈ orbitOf φ x) (hx : P x) (step : ∀ z, P z → P (φ z)) : P y := by
  have hpow (k : ℕ) : P ((φ ^ k) x) := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using step _ ih
  obtain ⟨k, rfl⟩ := ((mem_orbit_sameCycle φ x y).1 hy).exists_nat_pow_eq
  exact hpow k

variable [DecidableEq V]

theorem orbit_eq_of_face_iff (φ : Equiv.Perm V) {σ O : Finset V}
    (hO : O ∈ σ.image (orbitOf φ)) (v : V) : orbitOf φ v = O ↔ v ∈ O := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
  exact orbit_eq_iff_mem φ v x

theorem orbit_subset_face (φ : Equiv.Perm V) {σ O : Finset V}
    (hσ : σ.image φ = σ) (hO : O ∈ σ.image (orbitOf φ)) : O ⊆ σ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
  intro y hy
  apply holds_on_orbit φ hy hx
  intro z hz
  exact hσ ▸ Finset.mem_image_of_mem φ hz

theorem sum_over_face_orbits (φ : Equiv.Perm V) {σ : Finset V}
    (hσ : σ.image φ = σ) (a : V → ℕ) :
    ∑ O ∈ σ.image (orbitOf φ), ∑ v ∈ O, a v = ∑ v ∈ σ, a v := by
  classical
  calc
    _ = ∑ O ∈ σ.image (orbitOf φ), ∑ v ∈ σ.filter (fun v => orbitOf φ v = O), a v := by
      apply Finset.sum_congr rfl
      intro O hO
      have h : σ.filter (fun v => orbitOf φ v = O) = O := by
        ext v
        rw [Finset.mem_filter, orbit_eq_of_face_iff φ hO]
        exact ⟨And.right, fun hv => ⟨orbit_subset_face φ hσ hO hv, hv⟩⟩
      rw [h]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ hv => Finset.mem_image_of_mem _ hv) a

omit [DecidableEq V] in
theorem orbit_sum_of_fixed (φ : Equiv.Perm V) {a : V → ℕ}
    (ha : ∀ v, a (φ v) = a v) (x : V) :
    ∑ y ∈ orbitOf φ x, a y = (orbitOf φ x).card * a x := by
  calc
    _ = ∑ _y ∈ orbitOf φ x, a x := by
      apply Finset.sum_congr rfl
      intro y hy
      exact holds_on_orbit (P := fun z => a z = a x) φ hy rfl
        (fun z hz => (ha z).trans hz)
    _ = _ := by simp

theorem fixed_support_stable (φ : Equiv.Perm V) {a : V → ℕ}
    (ha : ∀ v, a (φ v) = a v) :
    (Finset.univ.filter (fun v => a v ≠ 0)).image φ =
      Finset.univ.filter (fun v => a v ≠ 0) := by
  ext x
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ha] using hy
  · intro hx
    refine Finset.mem_image.mpr ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
    have h : a x = a (φ.symm x) := by simpa using ha (φ.symm x)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← h] using hx

/-- On a stable face, record the total degree contributed by each orbit. -/
theorem card_face (φ : Equiv.Perm V) {σ : Finset V} (hσ : σ.image φ = σ)
    (d : ℕ) (M : Finset (V → ℕ))
    (hM : ∀ a, a ∈ M ↔ (∀ v, a v ≠ 0 ↔ v ∈ σ) ∧
      ∑ v, a v = d ∧ ∀ v, a (φ v) = a v) :
    (M.card : ℤ) = PowerSeries.coeff d (∏ O ∈ σ.image (orbitOf φ), geomTail O.card) := by
  classical
  let S := σ.image (orbitOf φ)
  let W := (Finset.finsuppAntidiag S d).filter
    (fun w => ∀ O ∈ S, 0 < w O ∧ O.card ∣ w O)
  have hW (w : Finset V →₀ ℕ) : w ∈ W ↔
      (∑ O ∈ S, w O) = d ∧ w.support ⊆ S ∧ ∀ O ∈ S, 0 < w O ∧ O.card ∣ w O := by
    simp only [W, Finset.mem_filter, Finset.mem_finsuppAntidiag, and_assoc]
  let encode (a : V → ℕ) : Finset V →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun O => if O ∈ S then ∑ v ∈ O, a v else 0)
  let decode (w : Finset V →₀ ℕ) (v : V) := w (orbitOf φ v) / (orbitOf φ v).card
  have hencode (a : V → ℕ) (O : Finset V) :
      encode a O = if O ∈ S then ∑ v ∈ O, a v else 0 := rfl
  have hmem (v : V) : orbitOf φ v ∈ S ↔ v ∈ σ :=
    ⟨fun ho => orbit_subset_face φ hσ ho (mem_own_orbit φ v), Finset.mem_image_of_mem _⟩
  have hcard (v : V) : 0 < (orbitOf φ v).card :=
    Finset.card_pos.mpr ⟨v, mem_own_orbit φ v⟩
  have hsum (a : V → ℕ) (hs : ∀ v, a v ≠ 0 ↔ v ∈ σ) :
      ∑ v ∈ σ, a v = ∑ v, a v := by
    apply Finset.sum_subset σ.subset_univ
    intro v _ hv
    by_contra hn
    exact hv ((hs v).1 hn)
  have hoff (w : Finset V →₀ ℕ) (hw : w ∈ W) {O : Finset V} (ho : O ∉ S) :
      w O = 0 :=
    Finsupp.notMem_support_iff.mp (fun hh => ho (((hW w).1 hw).2.1 hh))
  have hdecode_sum (w : Finset V →₀ ℕ) {O : Finset V} (hO : O ∈ S)
      (hdvd : O.card ∣ w O) : ∑ v ∈ O, decode w v = w O := by
    calc
      _ = ∑ _v ∈ O, w O / O.card := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [decode, (orbit_eq_of_face_iff φ hO v).2 hv]
      _ = O.card * (w O / O.card) := by simp
      _ = w O := Nat.mul_div_cancel_left' hdvd
  have hdecode_support (w : Finset V →₀ ℕ) (hw : w ∈ W) (v : V) :
      decode w v ≠ 0 ↔ v ∈ σ := by
    by_cases hv : v ∈ σ
    · obtain ⟨hp, hdvd⟩ := ((hW w).1 hw).2.2 _ ((hmem v).2 hv)
      refine iff_of_true ?_ hv
      intro hz
      have he := Nat.mul_div_cancel_left' hdvd
      change w (orbitOf φ v) / (orbitOf φ v).card = 0 at hz
      rw [hz, Nat.mul_zero] at he
      exact hp.ne' he.symm
    · have hz := hoff w hw (mt (hmem v).1 hv)
      simp [decode, hz, hv]
  have hbij : M.card = W.card := by
    apply Finset.card_nbij' encode decode
    · intro a ha
      obtain ⟨hs, hd, hf⟩ := (hM a).1 ha
      apply (hW _).2
      refine ⟨?_, ?_, ?_⟩
      · calc
          (∑ O ∈ S, encode a O) = ∑ O ∈ S, ∑ v ∈ O, a v :=
            Finset.sum_congr rfl (fun O hO => by rw [hencode, ite_eq_left hO])
          _ = ∑ v ∈ σ, a v := sum_over_face_orbits φ hσ a
          _ = d := (hsum a hs).trans hd
      · intro O hO
        by_contra h
        exact (Finsupp.mem_support_iff.mp hO) (by rw [hencode, ite_eq_right h])
      · intro O hO
        rw [hencode, ite_eq_left hO]
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hO
        rw [orbit_sum_of_fixed φ hf]
        exact ⟨Nat.mul_pos (hcard v) (Nat.pos_of_ne_zero ((hs v).2 hv)), ⟨a v, rfl⟩⟩
    · intro w hw
      apply (hM _).2
      refine ⟨hdecode_support w hw, ?_, fun v => by simp only [decode, orbit_apply φ v]⟩
      calc
        (∑ v, decode w v) = ∑ v ∈ σ, decode w v := (hsum _ (hdecode_support w hw)).symm
        _ = ∑ O ∈ S, ∑ v ∈ O, decode w v := (sum_over_face_orbits φ hσ _).symm
        _ = ∑ O ∈ S, w O := Finset.sum_congr rfl fun O hO =>
          hdecode_sum w hO (((hW w).1 hw).2.2 O hO).2
        _ = d := ((hW w).1 hw).1
    · intro a ha
      obtain ⟨hs, _, hf⟩ := (hM a).1 ha
      funext v
      change encode a (orbitOf φ v) / (orbitOf φ v).card = a v
      by_cases hv : v ∈ σ
      · rw [hencode, ite_eq_left ((hmem v).2 hv), orbit_sum_of_fixed φ hf]
        exact Nat.mul_div_cancel_left _ (hcard v)
      · have hav : a v = 0 := by
          by_contra hn
          exact hv ((hs v).1 hn)
        rw [hencode, ite_eq_right (mt (hmem v).1 hv), Nat.zero_div, hav]
    · intro w hw
      apply Finsupp.ext
      intro O
      rw [hencode]
      by_cases hO : O ∈ S
      · rw [ite_eq_left hO]
        exact hdecode_sum w hO (((hW w).1 hw).2.2 O hO).2
      · rw [ite_eq_right hO]
        exact (hoff w hw hO).symm
  change (M.card : ℤ) = PowerSeries.coeff d (∏ O ∈ S, geomTail O.card)
  rw [hbij, PowerSeries.coeff_prod]
  simp only [W, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro w _
  simp only [geomTail, PowerSeries.coeff_mk, Finset.prod_boole]
  split_ifs <;> rfl

end HXP5P71Aux

theorem P5P71.unitProof_P5P71 : P5P71.UNIT_P5P71 := by
  classical
  intro V _ _ Δ φ _ _
  apply PowerSeries.ext
  intro d
  rw [PowerSeries.coeff_mk, map_sum]
  let supp (a : V → ℕ) := Finset.univ.filter (fun v => a v ≠ 0)
  let M := (Finset.univ.piAntidiag d).filter
    (fun a : V → ℕ => supp a ∈ Δ ∧ ∀ v, a (φ v) = a v)
  have hM (a : V → ℕ) : a ∈ M ↔
      supp a ∈ Δ ∧ ∑ v, a v = d ∧ ∀ v, a (φ v) = a v := by
    simp [M, and_comm, and_left_comm]
  have hcount : P5P71.fixedMonomials Δ φ d = M.card := by
    have he : {a : V → ℕ | supp a ∈ Δ ∧ ∑ v, a v = d ∧ ∀ v, a (φ v) = a v} =
        (M : Set (V → ℕ)) := Set.ext fun a => (hM a).symm
    exact (congrArg Set.ncard he).trans (Set.ncard_coe_finset M)
  let stableFaces := Δ.filter (fun σ => σ.image φ = σ)
  have hsplit : M.card = ∑ σ ∈ stableFaces, (M.filter (fun a => supp a = σ)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro a ha
    obtain ⟨hΔ, _, hf⟩ := (hM a).1 ha
    exact Finset.mem_filter.mpr ⟨hΔ, HXP5P71Aux.fixed_support_stable φ hf⟩
  rw [hcount, hsplit, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  obtain ⟨hface, hstable⟩ := Finset.mem_filter.mp hσ
  apply HXP5P71Aux.card_face φ hstable
  intro a
  have hs : supp a = σ ↔ ∀ v, a v ≠ 0 ↔ v ∈ σ := by
    constructor
    · intro h v
      rw [← h]
      simp [supp]
    · intro h
      ext v
      simpa only [supp, Finset.mem_filter, Finset.mem_univ, true_and] using h v
  rw [Finset.mem_filter, hM]
  constructor
  · rintro ⟨⟨_, hd, hf⟩, he⟩
    exact ⟨hs.1 he, hd, hf⟩
  · rintro ⟨hh, hd, hf⟩
    have he := hs.2 hh
    exact ⟨⟨he.symm ▸ hface, hd, hf⟩, he⟩
