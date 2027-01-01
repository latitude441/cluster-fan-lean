/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Tdim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace JV12ODD

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- `R^(h+2)` fixes every vertex of `CPF(W)`. -/
def JV12_ODD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Odd χ.order →
      ∀ v ∈ verts (cpf cs χ), (Rx χ)^[χ.order + 2] v = v

def UNIT_JV12ODD : Prop := JV12_ODD

end JV12ODD

namespace HXJV12ODDAux

open F16 F18 HXRF HXRF.U01Aux

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

/-- Below the top two levels the Coxeter element acts on the root. At either
top level both coordinates change sign. -/
private theorem rx_at_level (Q : CoxFactor) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2)
    (hl : v.root ∈ lev Q.chi i) :
    Rx Q.chi v = if i < Q.chi.order then
        ⟨grp Q (Q.chi.prod true * Q.chi.prod false) v.root, v.pt⟩
      else ⟨-v.root, -v.pt⟩ := by
  classical
  have L := F44.levels_L1 Q
  obtain ⟨hw, hb⟩ := F44.top_levels Q.cs Q.chi L
  have ha : v.root ∈ aPos Q.cs := L.1 i (by omega) hl
  have ht : (v.root ∈ lev Q.chi Q.chi.order ∨ v.root ∈ lev Q.chi (Q.chi.order + 1)) ↔
      Q.chi.order ≤ i := by
    constructor
    · rintro (hw' | hb')
      · have : i = Q.chi.order := (L.2.1 _ ha).unique ⟨by omega, hl⟩ ⟨by omega, hw'⟩
        omega
      · have : i = Q.chi.order + 1 := (L.2.1 _ ha).unique ⟨by omega, hl⟩ ⟨le_rfl, hb'⟩
        omega
    · intro h
      rcases (show i = Q.chi.order ∨ i = Q.chi.order + 1 by omega) with h' | h'
      · exact Or.inl (h' ▸ hl)
      · exact Or.inr (h' ▸ hl)
  simp only [hw, hb, Set.mem_ofPred_eq] at ht
  rw [(F44.rx_eq Q.cs Q.chi L v hv).1]
  by_cases h : i < Q.chi.order
  · rw [ite_eq_left h, ite_eq_right (mt ht.mp (Nat.not_le_of_gt h)),
      Rphi_eq_grp_of_mem_lev_lt Q L h hl]
  · have htop := ht.mpr (by omega : Q.chi.order ≤ i)
    rw [ite_eq_right h, ite_eq_left htop]
    rcases htop with white | black
    · simp [Rphi, white]
    · simp [Rphi, black]

/-- After `n` rotations, `p` counts the ordinary steps and `q` counts the wraps. Each wrap
subtracts one full level period from the unwrapped level `i + 2 * n`. -/
private theorem rx_iterate_counts (Q : CoxFactor) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2)
    (hl : v.root ∈ lev Q.chi i) (n : ℕ) :
    ∃ j p q : ℕ, j < Q.chi.order + 2 ∧ ((Rx Q.chi)^[n] v).root ∈ lev Q.chi j ∧
      p + q = n ∧ j + q * (Q.chi.order + 2) = i + 2 * n ∧
      (Rx Q.chi)^[n] v =
        ⟨(-1 : ℝ) ^ q • grp Q ((Q.chi.prod true * Q.chi.prod false) ^ p) v.root,
         (-1 : ℝ) ^ q • v.pt⟩ := by
  induction n with
  | zero =>
    refine ⟨i, 0, 0, hi, hl, rfl, by simp, ?_⟩
    simp [grp]
  | succ n ih =>
    obtain ⟨j, p, q, hj, hlev, hcount, hbalance, hcoords⟩ := ih
    let w := (Rx Q.chi)^[n] v
    change w = _ at hcoords
    have hw : w ∈ verts (cpf Q.cs Q.chi) := Rx_pow_mem_verts_cpf Q n v hv
    have hstep := rx_at_level Q w hw hj hlev
    have hnext : (Rx Q.chi w).root ∈ lev Q.chi ((j + 2) % (Q.chi.order + 2)) := by
      rw [(F16.root_Rx_Sx Q.chi w).1, ← (F44.levels_L1 Q).2.2 j (by omega)]
      exact Set.mem_image_of_mem _ hlev
    rw [Function.iterate_succ_apply']
    by_cases h : j < Q.chi.order
    · have hj' : j + 2 < Q.chi.order + 2 := by omega
      refine ⟨j + 2, p + 1, q, hj', ?_, by omega, by omega, ?_⟩
      · simpa only [Nat.mod_eq_of_lt hj'] using hnext
      · rw [hstep, ite_eq_left h, hcoords]
        simp only [map_smul, pow_succ' (Q.chi.prod true * Q.chi.prod false), grp_mul]
    · let j' := j + 2 - (Q.chi.order + 2)
      have hj' : j' < Q.chi.order + 2 := by dsimp [j']; omega
      have hmod : (j + 2) % (Q.chi.order + 2) = j' := by
        rw [Nat.mod_eq_sub_mod (by omega : Q.chi.order + 2 ≤ j + 2), Nat.mod_eq_of_lt hj']
      refine ⟨j', p, q + 1, hj', hmod ▸ hnext, by omega, ?_, ?_⟩
      · dsimp [j']
        rw [Nat.succ_mul]
        omega
      · rw [hstep, ite_eq_right h, hcoords]
        simp [pow_succ]

private theorem rx_full_period (Q : CoxFactor) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[Q.chi.order + 2] v = v := by
  have hsing : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hv).2
  have ha := ((F16.singleton_mem_cpf Q.cs Q.chi v).mp hsing).1
  obtain ⟨i, ⟨hi, hl⟩, _⟩ := (F44.levels_L1 Q).2.1 v.root ha
  have hi' : i < Q.chi.order + 2 := by omega
  obtain ⟨j, p, q, hj, _, hcount, hbalance, hcoords⟩ :=
    rx_iterate_counts Q v hv hi' hl (Q.chi.order + 2)
  have hpos : 0 < Q.chi.order + 2 := by omega
  have hq : q = 2 := by
    have hdiv := congrArg (fun k : ℕ => k / (Q.chi.order + 2)) hbalance
    simpa only [Nat.add_mul_div_right j q hpos, Nat.add_mul_div_right i 2 hpos,
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hi', Nat.zero_add] using hdiv
  have hp : p = Q.chi.order := by omega
  have hc : (Q.chi.prod true * Q.chi.prod false) ^ Q.chi.order = 1 := pow_orderOf_eq_one _
  simpa [hp, hq, hc, grp] using hcoords

end HXJV12ODDAux

theorem JV12ODD.unitProof_JV12ODD : JV12ODD.UNIT_JV12ODD := by
  intro B W _ _ M _ _ cs hirr χ _ v hv
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  exact HXJV12ODDAux.rx_full_period Q v hv
