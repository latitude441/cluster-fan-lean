/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Cap52
public import Library.Steps.Cap52b
public import Library.Base044.Main
public import Library.Base056.Main
public import Library.Base052.Shared
public import Library.StepsL1l.M094

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7ROTL

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- The map `t_K` on roots, `K` the class of colour `b`: it fixes `-α_i` for `i` in the other class and applies `c_K` to every other root. (`J` is the class `true`, `J'` the class `false`.) -/
noncomputable def tClass (Q : CoxFactor) (b : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  if ∃ i, Q.chi.colour i = !b ∧ a = -simpleRoot i then a else CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod b) a

/-- The map `R_1 = t_{J'} t_J` of Fomin and Reading on the labels (`m = 1`: every positive label has the colour 1). -/
noncomputable def R1 (Q : CoxFactor) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := tClass Q false (tClass Q true a)

/-- `-1` is an element of `W`: some `z` acts as `-1` on `V`. -/
def HasNegOne (Q : CoxFactor) : Prop := ∃ z : Q.G, ∀ v : Q.B →₀ ℝ, CoxeterSystem.geometricRepresentation Q.cs z v = -v

/-- `R^k` acts on the vertices of `CPF` as the element `w` of `W`. -/
def PowIs (Q : CoxFactor) (k : ℕ) (w : Q.G) : Prop := ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] v = act Q.cs w v

/-- **Corollary 5.4 of the earlier paper on parabolic geometry and homology (The rotation on labels)**, whole, for every finite irreducible bicoloured Coxeter system. The label of a vertex `v` is `v.root`; the labels are
the almost positive roots `aPos`.
(a) on labels, `R` acts as the inverse of `R_1`;
(b) if `-1 ∈ W`, then `h` is even, `R^((h+2)/2)` acts on `CPF` as `-1`, and the orbit of every label under `R` has exactly `(h+2)/2` elements; if `-1 ∉ W`, then `R` has order `h + 2` on the labels;
(c) the elements of `⟨R⟩ ∩ W` are `1` and `-1` if `-1 ∈ W`, and `1` only otherwise. -/
def UNIT_P7ROTL : Prop :=
  ∀ Q : CoxFactor,
    -- (a)
    ((∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi v).root ∈ aPos Q.cs ∧ R1 Q (Rx Q.chi v).root = v.root) ∧
      ∀ a ∈ aPos Q.cs, R1 Q a ∈ aPos Q.cs ∧ ∀ v ∈ verts (cpf Q.cs Q.chi), v.root = R1 Q a → (Rx Q.chi v).root = a) ∧
    -- (b)
    (HasNegOne Q → Even Q.chi.order ∧ (∀ z : Q.G, (∀ v, CoxeterSystem.geometricRepresentation Q.cs z v = -v) → PowIs Q ((Q.chi.order + 2) / 2) z) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), {a | ∃ k : ℕ, a = ((Rx Q.chi)^[k] v).root}.ncard = (Q.chi.order + 2) / 2) ∧
    (¬ HasNegOne Q → (∀ v ∈ verts (cpf Q.cs Q.chi), ((Rx Q.chi)^[Q.chi.order + 2] v).root = v.root) ∧
      ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 → ∃ v ∈ verts (cpf Q.cs Q.chi), ((Rx Q.chi)^[k] v).root ≠ v.root) ∧
    -- (c)
    (∀ (k : ℕ) (w : Q.G), PowIs Q k w → w = 1 ∨ ∀ v, CoxeterSystem.geometricRepresentation Q.cs w v = -v) ∧
    ((∃ k : ℕ, PowIs Q k 1) ∧ ∀ z : Q.G, (∀ v, CoxeterSystem.geometricRepresentation Q.cs z v = -v) → ∃ k : ℕ, PowIs Q k z)

end P7ROTL

namespace P7ROTL

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem tClass_eq (b : Bool) (a : Q.B →₀ ℝ) : tClass Q b a = F32.tauC (F44.Bridge.to32 Q.chi) b a := by
  unfold tClass F32.tauC
  have h : (∃ i, Q.chi.colour i = !b ∧ a = -simpleRoot i) ↔ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ b ∧ a = -F32.simpleRoot i := by
    refine exists_congr fun i => and_congr ?_ Iff.rfl
    change _ ↔ Q.chi.colour i ≠ b
    cases Q.chi.colour i <;> cases b <;> simp
  by_cases hc : ∃ i, Q.chi.colour i = !b ∧ a = -simpleRoot i
  · rw [ite_eq_left hc, ite_eq_left (h.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt h.2 hc)]
    rfl

theorem rx_root (v : CPFVtx Q.B) : (Rx Q.chi v).root = Rphi Q.chi v.root := rfl

theorem labelPart : (∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi v).root ∈ aPos Q.cs ∧ R1 Q (Rx Q.chi v).root = v.root) ∧
    ∀ a ∈ aPos Q.cs, R1 Q a ∈ aPos Q.cs ∧ ∀ v ∈ verts (cpf Q.cs Q.chi), v.root = R1 Q a → (Rx Q.chi v).root = a := by
  have h1 : ∀ a ∈ aPos Q.cs, R1 Q (Rphi Q.chi a) = a := fun a ha => by
    have hr := (F44.Bridge.rphi_bijOn Q.cs Q.chi).mapsTo ha
    unfold R1
    rw [tClass_eq, tClass_eq, ← F44.Bridge.sphi_eq_tau Q.cs Q.chi, ← F44.Bridge.srphi_eq_tau Q.cs Q.chi (F44.Bridge.sphi_mem_aPos Q.cs Q.chi hr)]
    exact F44.Bridge.srphi_srphi Q.cs Q.chi ha
  refine ⟨fun v hv => ?_, fun a ha => ?_⟩
  · have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
    exact ⟨(F44.Bridge.rphi_bijOn Q.cs Q.chi).mapsTo ha, h1 _ ha⟩
  · obtain ⟨b, hb, rfl⟩ := (F44.Bridge.rphi_bijOn Q.cs Q.chi).surjOn ha
    rw [h1 b hb]
    exact ⟨hb, fun v _ hr => congrArg (Rphi Q.chi) hr⟩

/-- A power of `R` below the order that keeps a label acts on the vertex by `-1`. -/
theorem keep_label {k : ℕ} (hk : 0 < k) (hk' : k < Q.chi.order + 2) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) (hr : ((Rx Q.chi)^[k] v).root = v.root) :
    (Rx Q.chi)^[k] v = ⟨v.root, -v.pt⟩ := by
  have hne := ((CAP52.unitProof_CAP52 Q).2 k hk hk').1 v hv
  rcases F56.Rot.iterate_rx_pt Q k hv with h | h
  · refine absurd ?_ hne
    generalize (Rx Q.chi)^[k] v = u at hr h ⊢
    cases u; cases v
    cases hr; cases h
    rfl
  · generalize (Rx Q.chi)^[k] v = u at hr h ⊢
    cases u
    cases hr; cases h
    rfl

theorem label_iter (k : ℕ) (v : CPFVtx Q.B) : ((Rx Q.chi)^[k] v).root = (Rphi Q.chi)^[k] v.root := F52.Shared.rx_iter_root Q k v

theorem half_neg (hneg : HasNegOne Q) (z : Q.G) (hz : ∀ v, ρ Q.cs z v = -v) : PowIs Q ((Q.chi.order + 2) / 2) z := by
  have heven := TRADEARROWAux.order_even Q hneg
  have hh := F56.lemma_half Q 1 (F56.NegOne.isOpp_one Q hneg) heven
  have hzl : longest Q.cs Set.univ = z := F16.Glue.geometricRepresentation_injective Q.cs (LinearMap.ext fun v => (F56.NegOne.sig_w0_neg Q hneg v).trans (hz v).symm)
  intro v hv
  have := hh v hv
  rw [F56.Base.dact_one, hzl] at this
  exact this

/-- If a power of `R` acts on every vertex as `-1` on the vectors, then `-1 ∈ W`. -/
theorem negOne_mem {k : ℕ} (h : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] v = ⟨v.root, -v.pt⟩) : HasNegOne Q := by
  classical
  let f : Finset (Q.B →₀ ℝ) := Finset.univ.image fun i : Q.B => -simpleRoot i
  have hf : f ∈ gammaC Q.chi := by
    rw [F44.Bridge.mem_gammaC_iff]
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact F44.Vert.neg_simpleRoot_mem_aPos Q.cs i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi fun e => hab (by rw [e])
  let s : Finset (CPFVtx Q.B) := f.image fun a => ⟨a, xv Q.chi a⟩
  have hs : s ∈ cpf Q.cs Q.chi := by
    rw [F44.Bridge.mem_cpf_iff]
    refine ⟨f, hf, 1, fun v => ?_⟩
    rw [Finset.mem_image]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [F16.Glue.geometricRepresentation_one_apply]
  have hsv : ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun v hv => F56.Base.cpf_face_verts Q s hs hv
  have ht : s.image ((Rx Q.chi)^[k]) ∈ cpf Q.cs Q.chi := ((F56.Rot.iterate_rx_isSimpAut Q k).2 s hsv).1 hs
  obtain ⟨g, -, u, hu⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).1 ht
  have hui : ∀ i : Q.B, ρ Q.cs u (xv Q.chi (-simpleRoot i)) = -xv Q.chi (-simpleRoot i) := fun i => by
    have hm : (⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩ : CPFVtx Q.B) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h1 : (⟨-simpleRoot i, -xv Q.chi (-simpleRoot i)⟩ : CPFVtx Q.B) ∈ s.image ((Rx Q.chi)^[k]) := Finset.mem_image.2 ⟨_, hm, h _ (hsv _ hm)⟩
    obtain ⟨a, -, ha⟩ := (hu _).1 h1
    have h2 : a = -simpleRoot i := congrArg CPFVtx.root ha
    have h3 := congrArg CPFVtx.pt ha
    rw [h2] at h3
    exact h3
  refine ⟨u, fun v => ?_⟩
  have hv : v = ∑ i : Q.B, (-(v - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) v) i) • xv Q.chi (-simpleRoot i) := by
    have h1 : xv Q.chi (v - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) v) = v := (F44.Bridge.xv_eq_iff Q.cs Q.chi _ _).2 rfl
    refine h1.symm.trans ?_
    rw [F44.Bridge.xv_eq_iff, map_sum, ← Finset.sum_sub_distrib]
    have h2 : ∀ i : Q.B, ∀ c : ℝ, c • xv Q.chi (-simpleRoot i) - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) (c • xv Q.chi (-simpleRoot i)) = c • -simpleRoot i := fun i c => by
      rw [map_smul, ← smul_sub, F44.Bridge.xv_sub]
    simp only [h2]
    ext j
    simp [simpleRoot]
  have h1 : ρ Q.cs u v = ∑ i : Q.B, (-(v - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) v) i) • -xv Q.chi (-simpleRoot i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hui]
  rw [h1]
  conv_rhs => rw [hv]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => smul_neg _ _

/-- An element of `W` that acts on the vertices by a sign is that sign. -/
theorem eq_of_verts {w : Q.G} {e : ℝ} (h : ∀ v ∈ verts (cpf Q.cs Q.chi), ρ Q.cs w v.pt = e • v.pt) (v : Q.B →₀ ℝ) : ρ Q.cs w v = e • v := by
  classical
  have hv : v = ∑ i : Q.B, (-(v - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) v) i) • xv Q.chi (-simpleRoot i) := by
    have h1 : xv Q.chi (v - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) v) = v := (F44.Bridge.xv_eq_iff Q.cs Q.chi _ _).2 rfl
    refine h1.symm.trans ?_
    rw [F44.Bridge.xv_eq_iff, map_sum, ← Finset.sum_sub_distrib]
    have h2 : ∀ i : Q.B, ∀ c : ℝ, c • xv Q.chi (-simpleRoot i) - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) (c • xv Q.chi (-simpleRoot i)) = c • -simpleRoot i := fun i c => by
      rw [map_smul, ← smul_sub, F44.Bridge.xv_sub]
    simp only [h2]
    ext j
    simp [simpleRoot]
  have hi : ∀ i : Q.B, ρ Q.cs w (xv Q.chi (-simpleRoot i)) = e • xv Q.chi (-simpleRoot i) := fun i => by
    have hm := F44.Vert.mk_mem_verts Q.cs Q.chi (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) 1
    have := h _ hm
    rwa [F16.Glue.geometricRepresentation_one_apply] at this
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hi, smul_comm]

theorem label_mod (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[k] v = (Rx Q.chi)^[k % (Q.chi.order + 2)] v :=
  F52.Shared.rx_iter_mod Q k hv

theorem unitProof_P7ROTL : UNIT_P7ROTL := by
  classical
  intro Q
  have hper : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[Q.chi.order + 2] v = v := (CAP52.unitProof_CAP52 Q).1.1
  have hfree := (CAP52.unitProof_CAP52 Q).2
  have hodd : ¬ HasNegOne Q → ∀ k : ℕ, 0 < k → k < Q.chi.order + 2 → ∃ v ∈ verts (cpf Q.cs Q.chi), ((Rx Q.chi)^[k] v).root ≠ v.root := by
    intro hn k hk hk'
    by_contra hc
    push Not at hc
    exact hn (negOne_mem Q fun v hv => keep_label Q hk hk' hv (hc v hv))
  refine ⟨labelPart Q, fun hneg => ?_, fun hn => ⟨fun v hv => by rw [hper v hv], hodd hn⟩, fun k w hw => ?_, ⟨0, fun v _ => (F52.Shared.act_one Q.cs v).symm⟩, fun z hz => ⟨_, half_neg Q ⟨z, hz⟩ z hz⟩⟩
  · have heven := TRADEARROWAux.order_even Q hneg
    refine ⟨Nat.even_iff.2 heven, half_neg Q hneg, fun v hv => ?_⟩
    obtain ⟨z, hz⟩ := hneg
    have hhalf : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) / 2] v = ⟨v.root, -v.pt⟩ := fun v hv => by
      rw [half_neg Q ⟨z, hz⟩ z hz v hv]
      exact congrArg (CPFVtx.mk v.root) (hz v.pt)
    set e := (Q.chi.order + 2) / 2 with he
    have he2 : Q.chi.order + 2 = 2 * e := by omega
    have hvk : ∀ k, (Rx Q.chi)^[k] v ∈ verts (cpf Q.cs Q.chi) := fun k => F56.Base.iterate_rx_mem_verts Q k hv
    have hsub : ∀ k, ((Rx Q.chi)^[k] v).root = ((Rx Q.chi)^[k % e] v).root := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hlt : k < e
        · rw [Nat.mod_eq_of_lt hlt]
        · have h1 : k = e + (k - e) := by omega
          rw [Nat.mod_eq_sub_mod (by omega), ← ih (k - e) (by omega)]
          conv_lhs => rw [h1, Function.iterate_add_apply]
          rw [hhalf _ (hvk _)]
    have hinj : ∀ i < e, ∀ j < e, i ≤ j → ((Rx Q.chi)^[i] v).root = ((Rx Q.chi)^[j] v).root → i = j := by
      intro i hi j hj hij h
      by_contra hne
      have h1 : j = (j - i) + i := by omega
      rw [h1, Function.iterate_add_apply] at h
      have h2 := keep_label Q (k := j - i) (by omega) (by omega) (hvk i) h.symm
      have h3 : (Rx Q.chi)^[e - (j - i)] ((Rx Q.chi)^[j - i] ((Rx Q.chi)^[i] v)) = (Rx Q.chi)^[j - i] ((Rx Q.chi)^[i] v) := by
        rw [← Function.iterate_add_apply, show e - (j - i) + (j - i) = e by omega, hhalf _ (hvk i), h2]
      have h4 := F56.Base.iterate_rx_mem_verts Q (j - i) (hvk i)
      exact (hfree (e - (j - i)) (by omega) (by omega)).1 _ h4 h3
    have hset : {a | ∃ k : ℕ, a = ((Rx Q.chi)^[k] v).root} = ((Finset.range e).image fun k => ((Rx Q.chi)^[k] v).root : Finset (Q.B →₀ ℝ)) := by
      ext a
      rw [Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k % e, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), (hsub k).symm⟩
      · rintro ⟨k, -, rfl⟩
        exact ⟨k, rfl⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    rcases le_total i j with hij | hij
    · exact hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij h
    · exact (hinj j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi) hij h.symm).symm
  · have hlab : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k % (Q.chi.order + 2)] v = act Q.cs w v := fun v hv => by
      rw [← label_mod Q k hv]
      exact hw v hv
    by_cases h0 : k % (Q.chi.order + 2) = 0
    · left
      refine F16.Glue.geometricRepresentation_injective Q.cs (LinearMap.ext fun x => ?_)
      rw [F16.Glue.geometricRepresentation_one_apply]
      refine (eq_of_verts Q (e := 1) (fun v hv => ?_) x).trans (one_smul ℝ x)
      have := hlab v hv
      rw [h0] at this
      rw [one_smul]
      exact (congrArg CPFVtx.pt this).symm
    · right
      intro x
      refine (eq_of_verts Q (e := -1) (fun v hv => ?_) x).trans (neg_one_smul ℝ x)
      have h1 := hlab v hv
      have h2 := keep_label Q (Nat.pos_of_ne_zero h0) (Nat.mod_lt _ (by omega)) hv ((congrArg CPFVtx.root h1).trans rfl)
      rw [neg_one_smul]
      exact congrArg CPFVtx.pt (h1.symm.trans h2)

end P7ROTL
