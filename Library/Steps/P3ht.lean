/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3flat
public import Library.Steps.Cap52
public import Library.StepsL1l.M094
public import Library.Base056.Main
public import Library.Base052.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The earlier paper on the shellability of reflection-fixed complexes, Proposition 8.6 (the half-turn), and the half-turn sentence of Theorem 9.5. -/

namespace P3HT

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `R₀ = F' ∘ F` on the vertices, `F'` the map of the other class. -/
noncomputable def R0 (Q : CoxFactor) : Refl → CPFVtx Q.B → CPFVtx Q.B
  | Refl.S => fun v => Fx Q.chi Refl.SR (Fx Q.chi Refl.S v)
  | Refl.SR => fun v => Fx Q.chi Refl.S (Fx Q.chi Refl.SR v)

/-- The longest element. -/
noncomputable def w0 (Q : CoxFactor) : Q.G := longest Q.cs Set.univ

/-- `ι(b, y) = (b*, - w₀ y)` with `b* = - w₀ b`. -/
noncomputable def iota (Q : CoxFactor) (v : CPFVtx Q.B) : CPFVtx Q.B :=
  ⟨-F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q) v.root, -F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q) v.pt⟩

def NegOne (Q : CoxFactor) : Prop := ∀ x : Q.B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q) x = -x

/-- Proposition 8.6, and the half-turn sentence of Theorem 9.5 (last clause of (c)).

Source: fan paper, Question 13.4, for background only: it describes one case where the answer is known. The question is open for the other composites,
and this theorem does not answer it. The statement is a step from an earlier version of the paper.

Hand proof: Let F be S or S R, let F' be the other one, and R_0 = F' F. On the vertices R_0 is R for F = S R and the inverse of R for F = S. So a
power of R_0 fixes a vertex if and only if the same power of R does.

(a) R has the order h + 2 on the vertices by a theorem of this library, and so has R_0.

(b) Let h be even. The half-turn R^((h+2)/2) maps (b, y) to (-w_0 b, -y), by a theorem of this library. As R^(h+2) = 1, the half-turn of R_0 is the
same map.

(c) If w_0 = -1 on V, then h is even and -w_0 b = b, so the half-turn is the action of w_0 on the vertices. Hence the half-turn composed with w is the
action of w_0 w, and the orbit complexes are equal. For w = w_0 this is the identity, and the orbit complex is CPF(W). For each w the orbit complex of
an element of W is shellable and Cohen-Macaulay by a theorem of this library.

(d) Let h be even and w_0 /= -1. The map iota: (b, y) -> (-w_0 b, -w_0 y) is w_0 composed with the half-turn, so it is an automorphism of the complex.
It is an involution, because w_0^2 = 1. It is not the identity: if it fixed each vertex, then w_0 would map each simple root to its negative. For u in
W we have iota u iota = w_0 u w_0, because w_0 is linear. The half-turn composed with w is iota composed with w_0 w, so the two families of orbit
complexes are equal.

(e) If h is odd, then h + 2 is odd. If R_0^(2k) = 1 on the vertices, then h + 2 divides 2k, so it divides k and R_0^k = 1.

Fidelity: The printed text of the present paper has no numbered statement with these claims. The statement has no clause on the shellability of the
orbit complexes of the other powers of R composed with w. -/
def UNIT_P3P86 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl),
    -- (a)
    ((∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[Q.chi.order + 2] v = v) ∧
      ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 → ∃ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] v ≠ v) ∧
    -- (b)
    (Even Q.chi.order → ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[(Q.chi.order + 2) / 2] v =
      ⟨-F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q) v.root, -v.pt⟩) ∧
    -- (c)
    (NegOne Q → Even Q.chi.order ∧
      (∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[(Q.chi.order + 2) / 2] v = act Q.cs (w0 Q) v) ∧
      ∀ w : Q.G,
        (∀ x, F16.CoxeterSystem.geometricRepresentation Q.cs (w0 Q * w) x = -F16.CoxeterSystem.geometricRepresentation Q.cs w x) ∧
        (∀ k : ℕ, ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k + (Q.chi.order + 2) / 2] (act Q.cs w v) = (R0 Q F)^[k] (act Q.cs (w0 Q * w) v)) ∧
        orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) = orbitC (cpf Q.cs Q.chi) (act Q.cs (w0 Q * w)) ∧
        SimpIso (cpf Q.cs Q.chi) (orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs (w0 Q) v))) ∧
        SHL.Shellable (orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v))) ∧
        IsCM (orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)))) ∧
    -- (d)
    (Even Q.chi.order → ¬ NegOne Q →
      IsSimpAut (cpf Q.cs Q.chi) (iota Q) ∧ (∀ v, iota Q (iota Q v) = v) ∧ (∃ v ∈ verts (cpf Q.cs Q.chi), iota Q v ≠ v) ∧
      (∀ (u : Q.G) (v : CPFVtx Q.B), iota Q (act Q.cs u (iota Q v)) = act Q.cs (w0 Q * u * w0 Q) v) ∧
      (∀ w : Q.G, (∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v) = iota Q (act Q.cs (w0 Q * w) v)) ∧
        orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) =
          orbitC (cpf Q.cs Q.chi) (fun v => iota Q (act Q.cs (w0 Q * w) v))) ∧
      {K | ∃ w : Q.G, K = orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v))} =
        {K | ∃ u : Q.G, K = orbitC (cpf Q.cs Q.chi) (fun v => iota Q (act Q.cs u v))}) ∧
    -- (e)
    (Odd Q.chi.order → Odd (Q.chi.order + 2) ∧
      ∀ k : ℕ, (∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] ((R0 Q F)^[k] v) = v) →
        ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] v = v)

end P3HT

namespace HXP3HT

open F1 F16 F18 P3HT F56

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "Vx" => verts (cpf Q.cs Q.chi)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem r0_sr {v : CPFVtx Q.B} (hv : v ∈ Vx) : R0 Q Refl.SR v = Rx Q.chi v :=
  Base.fx_fx Q Refl.S (Base.rx_mem_verts Q hv)

theorem r0_s {v : CPFVtx Q.B} (hv : v ∈ Vx) : Rx Q.chi (R0 Q Refl.S v) = v := by

  have h1 := Base.fx_mem_verts Q Refl.S hv
  have h2 : R0 Q Refl.S v ∈ Vx := Base.fx_mem_verts Q Refl.SR h1
  rw [← r0_sr Q h2]
  change Fx Q.chi Refl.S (Fx Q.chi Refl.SR (Fx Q.chi Refl.SR (Fx Q.chi Refl.S v))) = v
  rw [Base.fx_fx Q Refl.SR h1, Base.fx_fx Q Refl.S hv]

theorem r0_mem (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ Vx) : R0 Q F v ∈ Vx := by
  cases F
  · exact Base.fx_mem_verts Q Refl.SR (Base.fx_mem_verts Q Refl.S hv)
  · exact Base.fx_mem_verts Q Refl.S (Base.fx_mem_verts Q Refl.SR hv)

theorem r0_iter_mem (F : Refl) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) : (R0 Q F)^[k] v ∈ Vx := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact r0_mem Q F ih

theorem r0_sr_iter (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) : (R0 Q Refl.SR)^[k] v = (Rx Q.chi)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, r0_sr Q (Base.iterate_rx_mem_verts Q k hv)]

theorem r0_s_iter (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) : (Rx Q.chi)^[k] ((R0 Q Refl.S)^[k] v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (R0 Q Refl.S), Function.iterate_succ_apply' (Rx Q.chi), ih (r0_mem Q Refl.S hv), r0_s Q hv]

/-- `R` is injective on the vertices, with its powers. -/
theorem rx_iter_inj (k : ℕ) {v v' : CPFVtx Q.B} (hv : v ∈ Vx) (hv' : v' ∈ Vx)
    (h : (Rx Q.chi)^[k] v = (Rx Q.chi)^[k] v') : v = v' :=
  (Rot.iterate_rx_isSimpAut Q k).1.injOn hv hv' h

theorem iter_fix (F : Refl) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) : (R0 Q F)^[k] v = v ↔ (Rx Q.chi)^[k] v = v := by
  cases F
  · have h := r0_s_iter Q k hv
    constructor
    · intro h1
      rw [h1] at h; exact h
    · intro h1
      exact rx_iter_inj Q k (r0_iter_mem Q Refl.S k hv) hv (h.trans h1.symm)
  · rw [r0_sr_iter Q k hv]

theorem rx_period {v : CPFVtx Q.B} (hv : v ∈ Vx) : (Rx Q.chi)^[Q.chi.order + 2] v = v :=
  (CAP52.unitProof_CAP52 Q).1.1 v hv

/-- An involutive power of `R` has the same value as the same power of `R₀`. -/
theorem r0_half (F : Refl) (heven : Even Q.chi.order) {v : CPFVtx Q.B} (hv : v ∈ Vx) :
    (R0 Q F)^[(Q.chi.order + 2) / 2] v = ⟨-ρ Q.cs (w0 Q) v.root, -v.pt⟩ := by
  have hh := F47.half_cpf Q.cs Q.irr Q.chi (Base.levelsL1_47 Q) heven
  cases F
  · refine Eq.trans ?_ (hh v hv)
    refine rx_iter_inj Q ((Q.chi.order + 2) / 2) (r0_iter_mem Q Refl.S _ hv) (Base.iterate_rx_mem_verts Q _ hv) ?_
    rw [r0_s_iter Q _ hv, ← Function.iterate_add_apply]
    have : (Q.chi.order + 2) / 2 + (Q.chi.order + 2) / 2 = Q.chi.order + 2 := by
      obtain ⟨k, hk⟩ := heven; omega
    rw [this, rx_period Q hv]
  · rw [r0_sr_iter Q _ hv]
    exact hh v hv

theorem w0_sq (x : Q.B →₀ ℝ) : ρ Q.cs (w0 Q) (ρ Q.cs (w0 Q) x) = x := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  have h : w0 Q * w0 Q = 1 := Base.w0_mul_self Q
  rw [h]
  exact F16.Glue.geometricRepresentation_one_apply Q.cs x

theorem r0_act (F : Refl) (u : Q.G) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ Vx) :
    (R0 Q F)^[k] (act Q.cs u v) = act Q.cs u ((R0 Q F)^[k] v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih (r0_mem Q F hv)]
    congr 1
    cases F
    · change Fx Q.chi Refl.SR (Fx Q.chi Refl.S (act Q.cs u v)) = act Q.cs u (Fx Q.chi Refl.SR (Fx Q.chi Refl.S v))
      rw [Base.fx_act Q Refl.S u hv, Base.fx_act Q Refl.SR u (Base.fx_mem_verts Q Refl.S hv)]
    · change Fx Q.chi Refl.S (Fx Q.chi Refl.SR (act Q.cs u v)) = act Q.cs u (Fx Q.chi Refl.S (Fx Q.chi Refl.SR v))
      rw [Base.fx_act Q Refl.SR u hv, Base.fx_act Q Refl.S u (Base.fx_mem_verts Q Refl.SR hv)]

theorem act_mul (u u' : Q.G) (v : CPFVtx Q.B) : act Q.cs (u * u') v = act Q.cs u (act Q.cs u' v) := by
  unfold act
  rw [F16.Glue.geometricRepresentation_mul_apply]

theorem iota_eq {v : CPFVtx Q.B} : iota Q v = act Q.cs (w0 Q) ⟨-ρ Q.cs (w0 Q) v.root, -v.pt⟩ := by
  unfold iota act
  rw [map_neg]

theorem p86 : UNIT_P3P86 := by
  intro Q F
  have hC := cpf_isComplex Q.cs Q.chi
  refine ⟨⟨fun v hv => (iter_fix Q F _ hv).2 (rx_period Q hv), fun k h0 hk => ?_⟩, fun he v hv => r0_half Q F he hv, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, h⟩ := (CAP52.unitProof_CAP52 Q).1.2 k h0 hk
    exact ⟨v, hv, fun h1 => h ((iter_fix Q F k hv).1 h1)⟩
  · intro hn
    have he : Even Q.chi.order := Nat.even_iff.2 (TRADEARROWAux.order_even Q ⟨w0 Q, hn⟩)
    have h1 : ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[(Q.chi.order + 2) / 2] v = act Q.cs (w0 Q) v := fun v hv => by
      rw [r0_half Q F he hv, hn, neg_neg]
      unfold act
      rw [hn]
    refine ⟨he, h1, fun w => ?_⟩
    have h2 : ∀ (w : Q.G) (k : ℕ), ∀ v ∈ verts (cpf Q.cs Q.chi),
        (R0 Q F)^[k + (Q.chi.order + 2) / 2] (act Q.cs w v) = (R0 Q F)^[k] (act Q.cs (w0 Q * w) v) := fun w k v hv => by
      rw [Function.iterate_add_apply, h1 _ (Base.act_mem_verts Q w hv), ← act_mul]
    have h3 : ∀ w : Q.G, orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) =
        orbitC (cpf Q.cs Q.chi) (act Q.cs (w0 Q * w)) := fun w =>
      Base.orbitC_congr _ hC _ _ fun v hv => by
        have := h2 w 0 v hv
        rwa [Nat.zero_add] at this
    refine ⟨fun x => by rw [F16.Glue.geometricRepresentation_mul_apply, hn], h2 w, h3 w, ?_, ?_, ?_⟩
    · rw [h3 (w0 Q), show w0 Q * w0 Q = 1 from Base.w0_mul_self Q]
      have h4 := ((P3FLAT.unitProof_P3P87 Q).1 1).2.2.1
      have h5 : P3FLAT.CPFX Q.cs Q.chi (P3FLAT.FixS Q.cs 1) = cpf Q.cs Q.chi := by
        ext s
        rw [HXP3FLAT.mem_CPFX]
        refine and_iff_left fun v _ => ?_
        rw [HXP3FLAT.mem_FixS]
        exact F16.Glue.geometricRepresentation_one_apply Q.cs _
      rw [h5] at h4
      exact h4
    · rw [h3 w]; exact ((P3FLAT.unitProof_P3T95 Q).2 _).1
    · rw [h3 w]; exact ((P3FLAT.unitProof_P3T95 Q).2 _).2.1
  · intro he hn
    have h1 : ∀ v ∈ verts (cpf Q.cs Q.chi), iota Q v = act Q.cs (w0 Q) ((R0 Q F)^[(Q.chi.order + 2) / 2] v) := fun v hv => by
      rw [r0_half Q F he hv, iota_eq]
    have hii : ∀ v, iota Q (iota Q v) = v := fun v => by
      unfold iota
      simp only [map_neg, neg_neg, w0_sq]
    have h2 : ∀ w : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi),
        (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v) = iota Q (act Q.cs (w0 Q * w) v) := fun w v hv => by
      have h3 := Base.act_mem_verts Q w hv
      rw [r0_half Q F he h3, act_mul]
      unfold iota
      simp only [act, w0_sq]
    have h3 : ∀ w : Q.G, orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) =
        orbitC (cpf Q.cs Q.chi) (fun v => iota Q (act Q.cs (w0 Q * w) v)) := fun w =>
      Base.orbitC_congr _ hC _ _ (h2 w)
    refine ⟨?_, hii, ?_, ?_, fun w => ⟨h2 w, h3 w⟩, ?_⟩
    · have hr : IsSimpAut (cpf Q.cs Q.chi) ((R0 Q F)^[(Q.chi.order + 2) / 2]) := by
        refine Rot.isSimpAut_iterate _ _ ?_ _
        cases F
        · exact Rot.isSimpAut_comp _ _ _ (Base.fx_isSimpAut Q Refl.SR) (Base.fx_isSimpAut Q Refl.S)
        · exact Rot.isSimpAut_comp _ _ _ (Base.fx_isSimpAut Q Refl.S) (Base.fx_isSimpAut Q Refl.SR)
      exact Rot.isSimpAut_congr _ _ _ (fun v hv => (h1 v hv).symm)
        (Rot.isSimpAut_comp _ _ _ (F52.Shared.act_isSimpAut Q (w0 Q)) hr)
    · by_contra hcon
      push Not at hcon
      refine hn fun x => ?_
      have h4 : ∀ i : Q.B, ρ Q.cs (w0 Q) (simpleRoot i) = -simpleRoot i := fun i => by
        have hv := (F44.Vert.mem_verts_cpf Q.cs Q.chi ⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩).2
          ⟨F44.Vert.neg_simpleRoot_mem_aPos Q.cs i, 1, (F16.Glue.geometricRepresentation_one_apply Q.cs _).symm⟩
        have := congrArg CPFVtx.root (hcon _ hv)
        change -ρ Q.cs (w0 Q) (-simpleRoot i) = -simpleRoot i at this
        rwa [map_neg, neg_neg] at this
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, hf, hg, neg_add]
      | single i c =>
        have e1 : Finsupp.single i c = c • simpleRoot i := by simp [simpleRoot]
        rw [e1, map_smul, h4 i, smul_neg]
    · intro u v
      rw [act_mul, act_mul]
      unfold iota act
      simp only [map_neg, neg_neg, w0_sq]
    · ext K
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w0 Q * w, h3 w⟩
      · rintro ⟨u, rfl⟩
        refine ⟨w0 Q * u, ?_⟩
        rw [h3, ← mul_assoc, show w0 Q * w0 Q = 1 from Base.w0_mul_self Q, one_mul]
  · intro ho
    refine ⟨by obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩, fun k hk v hv => ?_⟩
    -- the period divides `2 k`, so it divides `k`
    have hN : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k + k] v = v := fun v hv => by
      refine (iter_fix Q F (k + k) hv).1 ?_
      rw [Function.iterate_add_apply]; exact hk v hv
    have hdvd : ∀ m : ℕ, (∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[m] v = v) → Q.chi.order + 2 ∣ m := by
      intro m hm
      by_contra hnd
      have hr : 0 < m % (Q.chi.order + 2) := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      obtain ⟨v, hv, hne⟩ := (CAP52.unitProof_CAP52 Q).1.2 _ hr (Nat.mod_lt _ (by omega))
      refine hne ?_
      have h1 : ∀ q : ℕ, (Rx Q.chi)^[(Q.chi.order + 2) * q] v = v := fun q => by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, rx_period Q hv, ih]
      have h2 := hm v hv
      rw [← Nat.mod_add_div m (Q.chi.order + 2), Function.iterate_add_apply, h1] at h2
      exact h2
    have h1 := hdvd _ hN
    have h2 : Q.chi.order + 2 ∣ k := by
      have hcop : Nat.Coprime (Q.chi.order + 2) 2 := by
        rw [Nat.coprime_two_right]
        obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩
      refine hcop.dvd_of_dvd_mul_left ?_
      rwa [two_mul]
    obtain ⟨q, rfl⟩ := h2
    refine (iter_fix Q F _ hv).2 ?_
    clear hk hN h1
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, rx_period Q hv, ih]

end HXP3HT

theorem P3HT.unitProof_P3P86 : P3HT.UNIT_P3P86 := HXP3HT.p86
