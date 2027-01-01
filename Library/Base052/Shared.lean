/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base020.Main
public import Library.Base009.Main
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace Shared

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- A list product (in any monoid, no commutativity) over `Fin r` with all factors but the `j`-th equal to `1` is the
`j`-th factor (induction on `r`). -/
theorem prod_ofFn_single {W : Type} [Monoid W] : ∀ (r : ℕ) (f : Fin r → W) (j : Fin r),
    (∀ k, k ≠ j → f k = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => j.elim0
  | r + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    by_cases hj : j = 0
    · subst hj
      have h1 : (List.ofFn fun i : Fin r => f i.succ).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact h _ (Fin.succ_ne_zero i)
      rw [h1, mul_one]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      rw [h 0 (Ne.symm (Fin.succ_ne_zero j')), one_mul,
        prod_ofFn_single r (fun i => f i.succ) j' (fun k hk => h _ (fun hh => hk (Fin.succ_injective _ hh)))]

/-- The canonical form of the ambient system on `e_j(V_Q)` is the factor's form (from (mat) of `IsParaPres`):
`B_W(α_{e i}, e_* v) = B_Q(α_i, v)`. -/
theorem form_mapDomain {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (j : Fin pres.r) (i : (pres.Q j).B) (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (pres.e j i)) (Finsupp.mapDomain (pres.e j) v) =
      F16.CoxeterMatrix.geometricForm (pres.Q j).M (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single i' c =>
    rw [Finsupp.mapDomain_single]
    unfold F16.simpleRoot
    rw [F16.Glue.geometricForm_single_single, F16.Glue.geometricForm_single_single, hP.2.1 j i i']

end Internal

section Exports

/-! ### (a) bookkeeping -/

theorem act_root {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) :
    (act cs u v).root = v.root := rfl

/-- (a) `act` is an action: -/
theorem act_mul {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u u' : W) (v : CPFVtx B) :
    act cs (u * u') v = act cs u (act cs u' v) := by
  change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs (u * u') v.pt) =
    CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs u
      (F16.CoxeterSystem.geometricRepresentation cs u' v.pt))
  rw [map_mul, Module.End.mul_apply]

theorem act_one {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v : CPFVtx B) :
    act cs 1 v = v := by
  change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs 1 v.pt) = v
  rw [map_one, Module.End.one_apply]

theorem act_pt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) :
    (act cs u v).pt = F16.CoxeterSystem.geometricRepresentation cs u v.pt := rfl

/-- `δ` acts on `B →₀ ℝ` by `Finsupp.mapDomain`. -/
theorem dact_root {B : Type} (δ : Equiv.Perm B) (v : CPFVtx B) :
    (dact δ v).root = Finsupp.mapDomain δ v.root := rfl

theorem dact_pt {B : Type} (δ : Equiv.Perm B) (v : CPFVtx B) :
    (dact δ v).pt = Finsupp.mapDomain δ v.pt := rfl

theorem dact_mul {B : Type} (δ δ' : Equiv.Perm B) (v : CPFVtx B) :
    dact (δ * δ') v = dact δ (dact δ' v) := by
  show CPFVtx.mk (Finsupp.mapDomain (⇑δ ∘ ⇑δ') v.root) (Finsupp.mapDomain (⇑δ ∘ ⇑δ') v.pt) =
    CPFVtx.mk (Finsupp.mapDomain δ (Finsupp.mapDomain δ' v.root)) (Finsupp.mapDomain δ (Finsupp.mapDomain δ' v.pt))
  rw [Finsupp.mapDomain_comp, Finsupp.mapDomain_comp]

theorem dact_one {B : Type} (v : CPFVtx B) : dact (1 : Equiv.Perm B) v = v := by
  show CPFVtx.mk (Finsupp.mapDomain id v.root) (Finsupp.mapDomain id v.pt) = v
  rw [Finsupp.mapDomain_id, Finsupp.mapDomain_id]

theorem l1_44 (Q : CoxFactor) : F44.LevelsL1 Q.chi := F44.levels_L1 Q

theorem l1_47 (Q : CoxFactor) : F47.LevelsL1 Q.chi := F44.levels_L1 Q

theorem rx_root (Q : CoxFactor) (v : CPFVtx Q.B) : (Rx Q.chi v).root = Rphi Q.chi v.root :=
  (F16.root_Rx_Sx Q.chi v).1

theorem sx_root (Q : CoxFactor) (v : CPFVtx Q.B) : (Sx Q.chi v).root = Sphi Q.chi v.root :=
  (F16.root_Rx_Sx Q.chi v).2.1

theorem rx_iter_root (Q : CoxFactor) (k : ℕ) (v : CPFVtx Q.B) :
    ((Rx Q.chi)^[k] v).root = (Rphi Q.chi)^[k] v.root :=
  F47.OptApi.iterate_rx_root Q.chi v k

theorem root_mem_aPos (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    v.root ∈ aPos Q.cs :=
  ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1

theorem exists_vert_root (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    ∃ v ∈ verts (cpf Q.cs Q.chi), v.root = a :=
  ⟨⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xv Q.chi a)⟩, F44.Vert.mk_mem_verts Q.cs Q.chi ha 1, rfl⟩

/-! ### (b) vertex membership -/

theorem act_mem_verts (Q : CoxFactor) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs u v ∈ verts (cpf Q.cs Q.chi) :=
  F44.Vert.act_mem_verts Q.cs Q.chi u hv

theorem rx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  F47.OptApi.rx_mem_verts Q.cs Q.chi hv

theorem fx_mem_verts (Q : CoxFactor) (F : F16.Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F v ∈ verts (cpf Q.cs Q.chi) :=
  (F44.jvtgt Q F).1.1.mapsTo hv

theorem sx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Sx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  fx_mem_verts Q F16.Refl.S hv

theorem srx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    SRx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  fx_mem_verts Q F16.Refl.SR hv

theorem rx_iter_mem_verts (Q : CoxFactor) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[k] v ∈ verts (cpf Q.cs Q.chi) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact rx_mem_verts Q ih

theorem fxo_mem_verts (Q : CoxFactor) (F : Option F16.Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    FxO Q F v ∈ verts (cpf Q.cs Q.chi) := by
  cases F with
  | none => exact hv
  | some F => exact fx_mem_verts Q F hv

theorem dact_mem_verts (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D v ∈ verts (cpf Q.cs Q.chi) :=
  (F47.diag_cpf Q.cs Q.chi D hD.1 hD.2).2.1.1.mapsTo hv

theorem pieceT_mem_verts (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ)
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : pieceT Q F u δ v ∈ verts (cpf Q.cs Q.chi) :=
  fxo_mem_verts Q F (act_mem_verts Q u (dact_mem_verts Q hδ hv))

/-! ### (c) `R`, `S`, `SR`, `R^k` and the `W` action; dihedral relations, period, order -/

theorem fx_act (Q : CoxFactor) (F : F16.Refl) (q : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F (act Q.cs q v) = act Q.cs q (Fx Q.chi F v) :=
  (F44.jvtgt Q F).2.1 q v hv

theorem sx_act (Q : CoxFactor) (q : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Sx Q.chi (act Q.cs q v) = act Q.cs q (Sx Q.chi v) :=
  fx_act Q F16.Refl.S q hv

theorem srx_act (Q : CoxFactor) (q : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    SRx Q.chi (act Q.cs q v) = act Q.cs q (SRx Q.chi v) :=
  fx_act Q F16.Refl.SR q hv

theorem fxo_act (Q : CoxFactor) (F : Option F16.Refl) (q : Q.G) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : FxO Q F (act Q.cs q v) = act Q.cs q (FxO Q F v) := by
  cases F with
  | none => rfl
  | some F => exact fx_act Q F q hv

theorem rx_act (Q : CoxFactor) (q : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi (act Q.cs q v) = act Q.cs q (Rx Q.chi v) := by
  rw [(F44.rx_eq Q.cs Q.chi (l1_44 Q) (act Q.cs q v) (act_mem_verts Q q hv)).1,
    (F44.rx_eq Q.cs Q.chi (l1_44 Q) v hv).1, act_root, act_pt]
  split_ifs with hc
  · show CPFVtx.mk (Rphi Q.chi v.root) (-(F16.CoxeterSystem.geometricRepresentation Q.cs q v.pt)) =
      CPFVtx.mk (Rphi Q.chi v.root) (F16.CoxeterSystem.geometricRepresentation Q.cs q (-v.pt))
    rw [map_neg]
  · rfl

theorem rx_iter_act (Q : CoxFactor) (k : ℕ) :
    ∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[k] (act Q.cs q v) = act Q.cs q ((Rx Q.chi)^[k] v) := by
  intro q v hv
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rx_act Q q (rx_iter_mem_verts Q k hv)]

theorem fx_fx (Q : CoxFactor) (F : F16.Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F (Fx Q.chi F v) = v :=
  (F44.jvtgt Q F).2.2 v hv

theorem sx_sx (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : Sx Q.chi (Sx Q.chi v) = v :=
  fx_fx Q F16.Refl.S hv

theorem srx_srx (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    SRx Q.chi (SRx Q.chi v) = v :=
  fx_fx Q F16.Refl.SR hv

theorem rx_sx_rx (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi (Sx Q.chi (Rx Q.chi v)) = Sx Q.chi v := by
  have h1 : Sx Q.chi (Rx Q.chi (Sx Q.chi (Rx Q.chi v))) = v := srx_srx Q hv
  have h2 : Sx Q.chi (Sx Q.chi (Rx Q.chi (Sx Q.chi (Rx Q.chi v)))) = Sx Q.chi v := by rw [h1]
  rw [sx_sx Q (rx_mem_verts Q (sx_mem_verts Q (rx_mem_verts Q hv)))] at h2
  exact h2

/-- (c) `R^k S R^k = S` on the vertices (`S R^k S = R^-k`). -/
theorem rx_iter_sx_rx_iter (Q : CoxFactor) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[k] (Sx Q.chi ((Rx Q.chi)^[k] v)) = Sx Q.chi v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (Rx Q.chi) k v, Function.iterate_succ_apply,
      rx_sx_rx Q (rx_iter_mem_verts Q k hv), ih hv]

theorem rphi_iter_sphi_rphi_iter (Q : CoxFactor) (k : ℕ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    (Rphi Q.chi)^[k] (Sphi Q.chi ((Rphi Q.chi)^[k] a)) = Sphi Q.chi a := by
  -- `R^k` keeps `Φ_{≥-1}`; `R S R = S` there (from `S R S R = 1` and `S² = 1`); induction on `k`
  have hmem : ∀ k : ℕ, ∀ {b : Q.B →₀ ℝ}, b ∈ aPos Q.cs → (Rphi Q.chi)^[k] b ∈ aPos Q.cs := by
    intro k
    induction k with
    | zero => exact fun hb => hb
    | succ k ih =>
      intro b hb
      rw [Function.iterate_succ_apply']
      exact F47.Shared.rphi_mem_aPos Q.cs Q.chi (ih hb)
  have hRSR : ∀ {b : Q.B →₀ ℝ}, b ∈ aPos Q.cs → Rphi Q.chi (Sphi Q.chi (Rphi Q.chi b)) = Sphi Q.chi b := by
    intro b hb
    have h1 : Sphi Q.chi (Rphi Q.chi (Sphi Q.chi (Rphi Q.chi b))) = b := F47.Shared.sr_sr Q.cs Q.chi hb
    have h2 : Rphi Q.chi (Sphi Q.chi (Rphi Q.chi b)) ∈ aPos Q.cs :=
      F47.Shared.rphi_mem_aPos Q.cs Q.chi (F47.Shared.sphi_mem_aPos Q.cs Q.chi
        (F47.Shared.rphi_mem_aPos Q.cs Q.chi hb))
    have h3 := congrArg (Sphi Q.chi) h1
    rw [F47.Shared.sphi_sphi Q.cs Q.chi h2] at h3
    exact h3
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (Rphi Q.chi) k a, Function.iterate_succ_apply,
      hRSR (hmem k ha), ih ha]

/-- (c) the period: `R^{h+2} = 1` on the vertices, for every parity of `h` (route). -/
theorem rx_period (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[Q.chi.order + 2] v = v := by
  have hL := l1_47 Q
  have ha := root_mem_aPos Q hv
  obtain ⟨i, ⟨hi, hai⟩, _⟩ := hL.2.1 v.root ha
  have hn : 0 < Q.chi.order + 2 := by omega

  have key : ∀ k : ℕ, ((Rx Q.chi)^[k] v).pt = ((-1 : ℝ) ^ ((i + 2 * k) / (Q.chi.order + 2))) • v.pt := by
    intro k
    induction k with
    | zero =>
      have h0 : (i + 2 * 0) / (Q.chi.order + 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0, pow_zero, one_smul]
      rfl
    | succ k ih =>
      have hvk := rx_iter_mem_verts Q k hv
      have hr := Nat.mod_lt (i + 2 * k) hn
      have he : i + 2 * (k + 1) = i + 2 * k + 2 := by ring
      have hl := F47.OptApi.rx_lift Q.cs Q.chi hL _ hvk
      have hroot := rx_iter_root Q k v
      have htop_iff := F47.HalfApi.top_iff Q.cs Q.chi hL hi hai k
      rw [Function.iterate_succ_apply', he]
      by_cases hlow : (i + 2 * k) % (Q.chi.order + 2) < Q.chi.order
      · have hd := F47.HalfApi.div_step_low hn
          (by omega : (i + 2 * k) % (Q.chi.order + 2) + 2 < Q.chi.order + 2)
        rw [hd]
        have hntop : ((Rx Q.chi)^[k] v).root ∉ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
          rw [hroot, htop_iff]
          omega
        rw [hl.2 hntop]
        exact ih
      · have hd := F47.HalfApi.div_step_top (by omega : 2 ≤ Q.chi.order + 2)
          (by omega : Q.chi.order + 2 ≤ (i + 2 * k) % (Q.chi.order + 2) + 2)
        rw [hd]
        have htop : ((Rx Q.chi)^[k] v).root ∈ lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
          rw [hroot, htop_iff]
          omega
        rw [hl.1 htop]
        show -((Rx Q.chi)^[k] v).pt = _
        rw [ih, pow_succ, mul_neg_one, neg_smul]
  apply F47.OptApi.cpfVtx_ext
  · rw [rx_iter_root]
    exact (F47.rot_order_gamma Q.cs Q.chi hL).1 v.root ha
  · rw [key]
    have hq : (i + 2 * (Q.chi.order + 2)) / (Q.chi.order + 2) = 2 := by
      rw [show i + 2 * (Q.chi.order + 2) = (i + (Q.chi.order + 2)) + (Q.chi.order + 2) by ring,
        Nat.add_div_right _ hn, Nat.add_div_right _ hn, Nat.div_eq_of_lt (by omega : i < Q.chi.order + 2)]
    rw [hq]
    norm_num

theorem rx_iter_mod (Q : CoxFactor) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[k] v = (Rx Q.chi)^[k % (Q.chi.order + 2)] v := by
  have hper : ∀ q : ℕ, ∀ w ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) * q] w = w := by
    intro q
    induction q with
    | zero => intro w _; rfl
    | succ q ih =>
      intro w hw
      rw [Nat.mul_succ, Function.iterate_add_apply, rx_period Q hw, ih w hw]
  conv_lhs => rw [← Nat.div_add_mod k (Q.chi.order + 2)]
  rw [Function.iterate_add_apply, hper _ _ (rx_iter_mem_verts Q _ hv)]

/-- (c) the order of `R` on the vertices is exactly `h + 2` (route: No faithfulness input. -/
theorem rx_dvd (Q : CoxFactor) (d : ℕ) (hd : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[d] v = v) :
    Q.chi.order + 2 ∣ d := by
  have hL := l1_47 Q
  -- the point of a vertex is never `0` (`pt = σ(u) x_a`, `x_a - c x_a = a ≠ 0`)
  have hpt : ∀ v ∈ verts (cpf Q.cs Q.chi), v.pt ≠ 0 := by
    intro v hv
    obtain ⟨ha, u, hu⟩ := (F47.OptApi.mem_verts_iff Q.cs Q.chi v).mp hv
    intro h0
    rw [h0] at hu
    have hx : xv Q.chi v.root = 0 := by
      apply F16.Glue.geometricRepresentation_apply_injective Q.cs u
      rw [map_zero]
      exact hu.symm
    have h1 := F47.OptApi.xv_sub' Q.cs Q.chi v.root
    rw [hx, map_zero, sub_zero] at h1
    have hne : v.root ≠ 0 := by
      rcases (F16.mem_aPos Q.cs v.root).mp ha with h | ⟨i, hi⟩
      · exact F16.Glue.root_ne_zero Q.cs h.1
      · rw [hi]
        exact neg_ne_zero.mpr (F16.Glue.simpleRoot_ne_zero i)
    exact hne h1.symm
  obtain ⟨i0⟩ := Q.irr.1
  obtain ⟨v0, hv0, hv0r⟩ := exists_vert_root Q (F47.Shared.neg_simpleRoot_mem_aPos' Q.cs i0)
  -- on the roots: `(h + 2) ∣ 2 d`
  have h2d : Q.chi.order + 2 ∣ 2 * d := by
    refine (F47.rot_order_gamma Q.cs Q.chi hL).2 d v0.root (root_mem_aPos Q hv0) ?_
    have := congrArg CPFVtx.root (hd v0 hv0)
    rw [rx_iter_root] at this
    exact this
  rcases Nat.even_or_odd Q.chi.order with he | ho
  ·
    obtain ⟨m, hm⟩ := he
    have h1 : m + 1 ∣ d := by
      have h3 : 2 * (m + 1) ∣ 2 * d := by
        rw [show 2 * (m + 1) = Q.chi.order + 2 by omega]
        exact h2d
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
    obtain ⟨t, ht⟩ := h1
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨s, by rw [ht, hs, hm]; ring⟩
    · exfalso
      have hdm : d % (Q.chi.order + 2) = m + 1 := by
        rw [show d = (m + 1) + (Q.chi.order + 2) * s by rw [ht, hs, hm]; ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have h4 := rx_iter_mod Q d hv0
      rw [hdm, hd v0 hv0] at h4
      have h5 := F47.half_cpf Q.cs Q.irr Q.chi hL ⟨m, hm⟩ v0 hv0
      rw [show (Q.chi.order + 2) / 2 = m + 1 by omega, ← h4] at h5
      have h7 : v0.pt = -v0.pt := congrArg CPFVtx.pt h5
      apply hpt v0 hv0
      have h8 : (2 : ℝ) • v0.pt = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h7]
        exact neg_add_cancel _
      rcases smul_eq_zero.mp h8 with h9 | h9
      · norm_num at h9
      · exact h9
  · -- `h` odd: `h + 2` is odd, hence coprime to `2`
    have hcop : Nat.Coprime (Q.chi.order + 2) 2 := by
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_)
      obtain ⟨m, hm⟩ := ho
      omega
    exact hcop.dvd_of_dvd_mul_left h2d

/-! ### (d) the diagram action -/

/-- (d) the automorphism `φ_D : s_i ↦ s_{D i}` of the factor (Mathlib's `CoxeterSystem.lift`; a definition of the
proof library, not of the statement). -/
noncomputable def phiD (Q : CoxFactor) (D : Equiv.Perm Q.B) (hM : ∀ i i', Q.M (D i) (D i') = Q.M i i') :
    Q.G →* Q.G :=
  Q.cs.lift (G := Q.G) ⟨fun i => Q.cs.simple (D i), by
    intro i i'
    show (Q.cs.simple (D i) * Q.cs.simple (D i')) ^ Q.M i i' = 1
    rw [← hM i i']
    exact Q.cs.simple_mul_simple_pow (D i) (D i')⟩

theorem phiD_simple (Q : CoxFactor) (D : Equiv.Perm Q.B) (hM : ∀ i i', Q.M (D i) (D i') = Q.M i i') (i : Q.B) :
    phiD Q D hM (Q.cs.simple i) = Q.cs.simple (D i) := by
  unfold phiD
  exact Q.cs.lift_apply_simple _ i

/-- (d) `φ_D ∘ φ_D = id` when `D² = 1`. -/
theorem phiD_phiD (Q : CoxFactor) {D : Equiv.Perm Q.B} (hM : ∀ i i', Q.M (D i) (D i') = Q.M i i')
    (hDD : D * D = 1) (u : Q.G) : phiD Q D hM (phiD Q D hM u) = u := by
  have hD2 : ∀ i, D (D i) = i := fun i => by
    have := congrArg (fun p : Equiv.Perm Q.B => p i) hDD
    simpa [Equiv.Perm.mul_apply] using this
  refine Q.cs.simple_induction (p := fun u => phiD Q D hM (phiD Q D hM u) = u) u (fun i => ?_) ?_
    (fun w w' hw hw' => ?_)
  · rw [phiD_simple, phiD_simple, hD2]
  · rw [map_one, map_one]
  · rw [map_mul, map_mul, hw, hw']

/-- `dact D` does NOT commute
with `act u`. -/
theorem dact_act (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (u : Q.G) (v : CPFVtx Q.B) :
    dact D (act Q.cs u v) = act Q.cs (phiD Q D hD.1 u) (dact D v) :=
  (F47.diag_cpf Q.cs Q.chi D hD.1 hD.2).2.2 (phiD Q D hD.1) (phiD_simple Q D hD.1) u v

theorem dact_rx (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (Rx Q.chi v) = Rx Q.chi (dact D v) :=
  (F47.diag_rx_sx Q.cs Q.chi D hD.1 hD.2).2 (l1_47 Q) v hv

theorem dact_sx (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (Sx Q.chi v) = Sx Q.chi (dact D v) :=
  (F47.diag_rx_sx Q.cs Q.chi D hD.1 hD.2).1 v hv

theorem dact_rx_iter (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (k : ℕ) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D ((Rx Q.chi)^[k] v) = (Rx Q.chi)^[k] (dact D v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dact_rx Q hD (rx_iter_mem_verts Q k hv), ih]

theorem dact_fxo (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (F : Option F16.Refl) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (FxO Q F v) = FxO Q F (dact D v) := by
  cases F with
  | none => rfl
  | some F =>
    cases F with
    | S => exact dact_sx Q hD hv
    | SR =>
      show dact D (Sx Q.chi (Rx Q.chi v)) = Sx Q.chi (Rx Q.chi (dact D v))
      rw [dact_sx Q hD (rx_mem_verts Q hv), dact_rx Q hD hv]

/-! ### (e) simplicial automorphisms -/

theorem isSimpAut_comp {V : Type*} [LinearOrder V] (X : Finset (Finset V)) {T T' : V → V} (hT : IsSimpAut X T)
    (hT' : IsSimpAut X T') : IsSimpAut X (T ∘ T') := by
  refine ⟨hT.1.comp hT'.1, fun s hs => ?_⟩
  have hs' : s.image T' ⊆ verts X := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hT'.1.mapsTo (hs hy)
  rw [hT'.2 s hs, hT.2 _ hs', Finset.image_image]

theorem isSimpAut_congr {V : Type*} [LinearOrder V] (X : Finset (Finset V)) {T T' : V → V} (hT : IsSimpAut X T)
    (h : ∀ v ∈ verts X, T' v = T v) : IsSimpAut X T' := by
  refine ⟨hT.1.congr (fun v hv => (h v hv).symm), fun s hs => ?_⟩
  have himg : s.image T' = s.image T := Finset.image_congr (fun v hv => h v (hs hv))
  rw [himg]
  exact hT.2 s hs

theorem act_isSimpAut (Q : CoxFactor) (u : Q.G) : IsSimpAut (cpf Q.cs Q.chi) (act Q.cs u) := by
  have hinv : ∀ v, act Q.cs u⁻¹ (act Q.cs u v) = v := fun v => by
    rw [← act_mul, inv_mul_cancel, act_one]
  have hinv' : ∀ v, act Q.cs u (act Q.cs u⁻¹ v) = v := fun v => by
    rw [← act_mul, mul_inv_cancel, act_one]
  refine ⟨⟨fun v hv => act_mem_verts Q u hv, fun v _ w _ hvw => ?_,
    fun v hv => ⟨act Q.cs u⁻¹ v, act_mem_verts Q u⁻¹ hv, hinv' v⟩⟩,
    fun s _ => ⟨fun h => F16.act_mem_cpf Q.cs Q.chi s h u, fun h => ?_⟩⟩
  · rw [← hinv v, hvw, hinv w]
  · have h2 := F16.act_mem_cpf Q.cs Q.chi _ h u⁻¹
    have h3 : (s.image (act Q.cs u)).image (act Q.cs u⁻¹) = s := by
      rw [Finset.image_image]
      exact (Finset.image_congr (f := act Q.cs u⁻¹ ∘ act Q.cs u) (g := id) (fun v _ => hinv v)).trans
        Finset.image_id
    rwa [h3] at h2

theorem fx_isSimpAut (Q : CoxFactor) (F : F16.Refl) : IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) :=
  (F44.jvtgt Q F).1

theorem fxo_isSimpAut (Q : CoxFactor) (F : Option F16.Refl) : IsSimpAut (cpf Q.cs Q.chi) (FxO Q F) := by
  cases F with
  | none =>
    show IsSimpAut (cpf Q.cs Q.chi) id
    exact ⟨Set.bijOn_id _, fun s _ => by rw [Finset.image_id]⟩
  | some F => exact fx_isSimpAut Q F

theorem rx_isSimpAut (Q : CoxFactor) : IsSimpAut (cpf Q.cs Q.chi) (Rx Q.chi) :=
  isSimpAut_congr _ (isSimpAut_comp _ (fx_isSimpAut Q F16.Refl.S) (fx_isSimpAut Q F16.Refl.SR))
    (fun v hv => (sx_sx Q (rx_mem_verts Q hv)).symm)

theorem rx_iter_isSimpAut (Q : CoxFactor) (k : ℕ) : IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[k]) := by
  induction k with
  | zero =>
    show IsSimpAut (cpf Q.cs Q.chi) id
    exact ⟨Set.bijOn_id _, fun s _ => by rw [Finset.image_id]⟩
  | succ k ih =>
    rw [Function.iterate_succ']
    exact isSimpAut_comp _ (rx_isSimpAut Q) ih

theorem dact_isSimpAut (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) :
    IsSimpAut (cpf Q.cs Q.chi) (dact D) :=
  (F47.diag_cpf Q.cs Q.chi D hD.1 hD.2).2.1

theorem pieceT_isSimpAut (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) {δ : Equiv.Perm Q.B} (hδ : IsColDiag Q δ) :
    IsSimpAut (cpf Q.cs Q.chi) (pieceT Q F u δ) :=
  isSimpAut_comp _ (fxo_isSimpAut Q F) (isSimpAut_comp _ (act_isSimpAut Q u) (dact_isSimpAut Q hδ))

/-! ### (f) faithfulness use and the induced automorphism -/

theorem act_inj
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    (Q : CoxFactor) {q q' : Q.G} (h : ∀ v ∈ verts (cpf Q.cs Q.chi), act Q.cs q v = act Q.cs q' v) : q = q' := by
  have h1 : q'⁻¹ * q = 1 := hFA Q.cs Q.chi (q'⁻¹ * q) (fun v hv => by
    rw [act_mul, h v hv, ← act_mul, inv_mul_cancel, act_one])
  exact (inv_mul_eq_one.mp h1).symm

/-- if `L` is an `n`-semilinear simplicial automorphism of `CPF(Q)` (`hn`, `hsemi` in the
setting's words, for any group map `iota : Q.G →* W`) and `Gl ∘ L = Gr ∘ dact D ∘ act u' ∘ Gl` on the vertices, with `Gl`,
`Gr` commuting with `Q` on the vertices, `Gl` injective on the vertices and mapping them to vertices (e.g. both sides of
`L q L⁻¹`; (FA) through `act_inj`, `L` onto the vertices). -/
theorem induced_of_form
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    {W : Type} [Group W] (Q : CoxFactor) (iota : Q.G →* W)
    (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L) (n : W)
    (hn : ∀ q : Q.G, ∃ q' : Q.G, n * iota q * n⁻¹ = iota q')
    (hsemi : ∀ q q' : Q.G, iota q' = n * iota q * n⁻¹ →
      ∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs q v) = act Q.cs q' (L v))
    (Gl Gr : CPFVtx Q.B → CPFVtx Q.B)
    (hGl : ∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), Gl (act Q.cs q v) = act Q.cs q (Gl v))
    (hGlm : ∀ v ∈ verts (cpf Q.cs Q.chi), Gl v ∈ verts (cpf Q.cs Q.chi))
    (hGli : Set.InjOn Gl (verts (cpf Q.cs Q.chi) : Set (CPFVtx Q.B)))
    (hGr : ∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), Gr (act Q.cs q v) = act Q.cs q (Gr v))
    (D : Equiv.Perm Q.B) (hD : IsColDiag Q D) (u' : Q.G)
    (hform : ∀ v ∈ verts (cpf Q.cs Q.chi), Gl (L v) = Gr (dact D (act Q.cs u' (Gl v)))) :
    ∀ q : Q.G, n * iota q * n⁻¹ = iota (phiD Q D hD.1 (u' * q * u'⁻¹)) := by
  intro q
  obtain ⟨q', hq'⟩ := hn q
  set q'' := phiD Q D hD.1 (u' * q * u'⁻¹) with hq''
  have hmul : phiD Q D hD.1 (u' * q) = q'' * phiD Q D hD.1 u' := by
    rw [hq'', ← map_mul, inv_mul_cancel_right]
  -- `Gl (L (q w))` computed twice: by `hsemi` (`q'`) and by the vertex form (`q''`)
  have key : ∀ w ∈ verts (cpf Q.cs Q.chi), act Q.cs q' (Gl (L w)) = act Q.cs q'' (Gl (L w)) := by
    intro w hw
    have hLw : L w ∈ verts (cpf Q.cs Q.chi) := hL.1.mapsTo hw
    have hqw : act Q.cs q w ∈ verts (cpf Q.cs Q.chi) := act_mem_verts Q q hw
    have hGw := hGlm w hw
    have hA : Gl (L (act Q.cs q w)) = act Q.cs q' (Gl (L w)) := by
      rw [hsemi q q' hq'.symm w hw, hGl q' (L w) hLw]
    have hverts1 : dact D (act Q.cs u' (Gl w)) ∈ verts (cpf Q.cs Q.chi) :=
      dact_mem_verts Q hD (act_mem_verts Q u' hGw)
    have hB : Gl (L (act Q.cs q w)) = act Q.cs q'' (Gl (L w)) := by
      have e1 : dact D (act Q.cs u' (act Q.cs q (Gl w))) =
          act Q.cs q'' (dact D (act Q.cs u' (Gl w))) := by
        rw [← act_mul Q.cs u' q (Gl w), dact_act Q hD, hmul, act_mul, ← dact_act Q hD u' (Gl w)]
      rw [hform _ hqw, hGl q w hw, e1, hGr q'' _ hverts1, ← hform w hw]
    rw [← hA, hB]
  have hqq : q' = q'' := by
    refine act_inj hFA Q (fun v hv => ?_)
    obtain ⟨w, hw, rfl⟩ := hL.1.surjOn hv
    apply hGli (act_mem_verts Q q' (hL.1.mapsTo hw)) (act_mem_verts Q q'' (hL.1.mapsTo hw))
    rw [hGl q' _ (hL.1.mapsTo hw), hGl q'' _ (hL.1.mapsTo hw)]
    exact key w hw
  rw [hq', hqq]

/-- under the hypotheses of `induced_of_form`,
`(n ι(u')⁻¹) ι(s_i) (n ι(u')⁻¹)⁻¹ = ι(s_{D i})` (`q = u'⁻¹ s_i u'` in `induced_of_form`, `phiD_simple`). -/
theorem induced_simple_of_form
    (hFA : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (u' : W'),
      (∀ v ∈ verts (cpf cs' χ'), act cs' u' v = v) → u' = 1)
    {W : Type} [Group W] (Q : CoxFactor) (iota : Q.G →* W)
    (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L) (n : W)
    (hn : ∀ q : Q.G, ∃ q' : Q.G, n * iota q * n⁻¹ = iota q')
    (hsemi : ∀ q q' : Q.G, iota q' = n * iota q * n⁻¹ →
      ∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs q v) = act Q.cs q' (L v))
    (Gl Gr : CPFVtx Q.B → CPFVtx Q.B)
    (hGl : ∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), Gl (act Q.cs q v) = act Q.cs q (Gl v))
    (hGlm : ∀ v ∈ verts (cpf Q.cs Q.chi), Gl v ∈ verts (cpf Q.cs Q.chi))
    (hGli : Set.InjOn Gl (verts (cpf Q.cs Q.chi) : Set (CPFVtx Q.B)))
    (hGr : ∀ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), Gr (act Q.cs q v) = act Q.cs q (Gr v))
    (D : Equiv.Perm Q.B) (hD : IsColDiag Q D) (u' : Q.G)
    (hform : ∀ v ∈ verts (cpf Q.cs Q.chi), Gl (L v) = Gr (dact D (act Q.cs u' (Gl v)))) :
    ∀ i, (n * (iota u')⁻¹) * iota (Q.cs.simple i) * (n * (iota u')⁻¹)⁻¹ = iota (Q.cs.simple (D i)) := by
  intro i
  have h := induced_of_form hFA Q iota L hL n hn hsemi Gl Gr hGl hGlm hGli hGr D hD u' hform
    (u'⁻¹ * Q.cs.simple i * u')
  have e1 : u' * (u'⁻¹ * Q.cs.simple i * u') * u'⁻¹ = Q.cs.simple i := by group
  rw [e1, phiD_simple] at h
  rw [← h, map_mul, map_mul, map_inv]
  group

theorem opp_involutive (Q : CoxFactor) : Function.Involutive (F16.opp Q.cs Set.univ) :=
  (F9.opp_univ_involutive Q.cs).1

/-- (g) `ι` as a permutation (a definition of the proof library). -/
noncomputable def oppPerm (Q : CoxFactor) : Equiv.Perm Q.B :=
  Function.Involutive.toPerm (F16.opp Q.cs Set.univ) (opp_involutive Q)

theorem oppPerm_apply (Q : CoxFactor) (i : Q.B) : oppPerm Q i = F16.opp Q.cs Set.univ i := rfl

theorem oppPerm_mul_self (Q : CoxFactor) : oppPerm Q * oppPerm Q = 1 :=
  Equiv.ext fun i => opp_involutive Q i

theorem oppPerm_matrix (Q : CoxFactor) : ∀ i i', Q.M (oppPerm Q i) (oppPerm Q i') = Q.M i i' :=
  fun i i' => (F9.opp_univ_involutive Q.cs).2 i i'

theorem oppPerm_isColDiag (Q : CoxFactor) (heven : Even Q.chi.order) : IsColDiag Q (oppPerm Q) := by
  refine ⟨oppPerm_matrix Q, fun i => ?_⟩
  have h := (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1.mp heven i
  exact h

/-- `D w₀ D⁻¹ = w₀`. -/
theorem oppPerm_comm (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : ∀ i i', Q.M (D i) (D i') = Q.M i i') :
    oppPerm Q * D = D * oppPerm Q := by
  ext i
  exact (F20.lemma0_w0 Q.cs D hD).2 i

/-- `σ(w₀) α_i = -α_{ι i}`, both sides linear. -/
theorem neg_longest_eq_mapDomain (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    -(F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ) a) =
      Finsupp.mapDomain (oppPerm Q) a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, neg_zero, Finsupp.mapDomain_zero]
  | add f g hf hg => rw [map_add, neg_add, Finsupp.mapDomain_add, hf, hg]
  | single i c =>
    have h1 : F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ) (simpleRoot i) =
        -simpleRoot (F16.opp Q.cs Set.univ i) := F9.longest_simpleRoot Q.cs i
    have h2 : Finsupp.single i c = c • simpleRoot i := by
      unfold F16.simpleRoot
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h2, map_smul, h1, smul_neg, neg_neg, Finsupp.mapDomain_smul]
    unfold F16.simpleRoot
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    all_goals rfl

/-- (g) `w₀² = 1`. -/
theorem longest_mul_self (Q : CoxFactor) : F16.longest Q.cs Set.univ * F16.longest Q.cs Set.univ = 1 := by
  exact F9.Glue.longest_mul_self Q.cs

/-- (g) `w₀ s_i w₀ = s_{ι i}`. -/
theorem longest_conj_simple (Q : CoxFactor) (i : Q.B) :
    F16.longest Q.cs Set.univ * Q.cs.simple i * F16.longest Q.cs Set.univ = Q.cs.simple (oppPerm Q i) := by
  exact (F9.Glue.opp_univ_spec Q.cs).2.1 i

/-- `R^{(h+2)/2} (a, y) = (-σ(w₀) a, -y)`, and `neg_longest_eq_mapDomain`, `w₀² = 1`. -/
theorem half_vert (Q : CoxFactor) (heven : Even Q.chi.order) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[(Q.chi.order + 2) / 2] v = act Q.cs (F16.longest Q.cs Set.univ) (dact (oppPerm Q) v) := by
  rw [F47.half_cpf Q.cs Q.irr Q.chi (l1_47 Q) heven v hv]
  apply F47.OptApi.cpfVtx_ext
  · show -(F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ) v.root) =
      Finsupp.mapDomain (oppPerm Q) v.root
    exact neg_longest_eq_mapDomain Q v.root
  · show -v.pt = F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ)
      (Finsupp.mapDomain (oppPerm Q) v.pt)
    rw [← neg_longest_eq_mapDomain Q v.pt, map_neg, ← F16.Glue.geometricRepresentation_mul_apply,
      longest_mul_self Q, F16.Glue.geometricRepresentation_one_apply]

/-! ### (h) the parabolic transport and the factor elements -/

/-- `σ_W(ι_j x)` acts on `σ_W(y) e_j(V_Q)` as `σ_Q(x)` acts on `V_Q` (`e_j` = `mapDomain`
of the index map; from (gen) and (mat) of `IsParaPres`, by `CoxeterSystem.simple_induction` on `x`; the geometric forms
agree on `e_j(V_Q)` by (mat)). -/
theorem iota_transport {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (x : (pres.Q j).G) (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota j x)
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j) v)) =
      F16.CoxeterSystem.geometricRepresentation cs pres.y
        (Finsupp.mapDomain (pres.e j) (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs x v)) := by
  revert v
  refine (pres.Q j).cs.simple_induction (p := fun x => ∀ v : (pres.Q j).B →₀ ℝ,
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota j x)
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (Finsupp.mapDomain (pres.e j) v)) =
      F16.CoxeterSystem.geometricRepresentation cs pres.y
        (Finsupp.mapDomain (pres.e j) (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs x v))) x
    (fun i v => ?_) (fun v => ?_) (fun w w' hw hw' v => ?_)
  · -- (gen): `ι_j(s_i) = y s_{e i} y⁻¹`; `σ(s_{e i})` and `σ_Q(s_i)` agree on `e_j(V_Q)` by (mat)
    rw [hP.1 j i, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricRepresentation_simple_apply, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
      F47.Shared.mapDomain_simpleRoot, form_mapDomain cs χ σ pres hP j i v]
  · simp only [map_one, Module.End.one_apply]
  · rw [map_mul (pres.iota j), F16.Glue.geometricRepresentation_mul_apply cs (pres.iota j w) (pres.iota j w'),
      F16.Glue.geometricRepresentation_mul_apply (pres.Q j).cs w w' v, hw' v, hw _]

theorem pelt_mulSingle {B W : Type} [Group W] (pres : ParaPres B W) (j : Fin pres.r) (q : (pres.Q j).G) :
    pelt pres (Pi.mulSingle j q) = pres.iota j q := by
  unfold pelt
  refine (prod_ofFn_single pres.r _ j (fun k hk => ?_)).trans ?_
  · simp only [Pi.mulSingle_eq_of_ne hk, map_one]
  · simp only [Pi.mulSingle_eq_same]

end Exports

end Shared

end F52
