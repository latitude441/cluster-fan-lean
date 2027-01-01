/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap51k
public import Library.Steps.Cap52

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7CELLS

open F16

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The cell of a face: its images under the rotation `R^b`, `0 ≤ b < h + 2`. -/
noncomputable def cell (Q : F18.CoxFactor) (σ : Finset (CPFVtx Q.B)) : Finset (Finset (CPFVtx Q.B)) :=
  (Finset.range (Q.chi.order + 2)).image fun b => σ.image ((Rx Q.chi)^[b])

/-- The faces of the cell of `σ` mapped onto themselves by `T_F = F ∘ w`. -/
noncomputable def cellFixed (Q : F18.CoxFactor) (w : Q.G) (F : Refl) (σ : Finset (CPFVtx Q.B)) :
    Finset (Finset (CPFVtx Q.B)) :=
  (cell Q σ).filter fun τ => τ.image (Tmap Q.chi F w) = τ

/-- The number of vertex orbits `{v, T v}` of `T` on the vertices of `τ`. -/
noncomputable def orbs {V : Type} [DecidableEq V] (T : V → V) (τ : Finset V) : ℕ :=
  (τ.image fun v => ({v, T v} : Finset V)).card

/-- Parity cells, parts (a) and (b), for `h` even. -/
def UNIT_P7CELLS : Prop :=
  ∀ Q : F18.CoxFactor, Even Q.chi.order → ∀ w : Q.G,
    ((∀ F : Refl, ∀ s ∈ cpf Q.cs Q.chi, s.image (Tmap Q.chi F w) = s → s ∈ CAP51K.cpfY Q w) ∧
      (∀ s ∈ CAP51K.cpfY Q w, s.image (Rx Q.chi) ∈ CAP51K.cpfY Q w) ∧
      (∀ F : Refl, ∀ s ∈ CAP51K.cpfY Q w, s.image (Tmap Q.chi F w) ∈ CAP51K.cpfY Q w)) ∧
    ∀ σ ∈ CAP51K.cpfY Q w, σ.Nonempty →
      (cell Q σ).card = Q.chi.order + 2 ∧
      (((cellFixed Q w Refl.S σ).card = 2 ∧ (cellFixed Q w Refl.SR σ).card = 0) ∨
        ((cellFixed Q w Refl.S σ).card = 0 ∧ (cellFixed Q w Refl.SR σ).card = 2) ∨
        ((cellFixed Q w Refl.S σ).card = 0 ∧ (cellFixed Q w Refl.SR σ).card = 0)) ∧
      ∀ F : Refl, ∀ τ ∈ cellFixed Q w F σ,
        τ.image ((Rx Q.chi)^[(Q.chi.order + 2) / 2]) ∈ cellFixed Q w F σ ∧
        τ.image ((Rx Q.chi)^[(Q.chi.order + 2) / 2]) ≠ τ ∧
        orbs (Tmap Q.chi F w) (τ.image ((Rx Q.chi)^[(Q.chi.order + 2) / 2])) = orbs (Tmap Q.chi F w) τ

end P7CELLS

namespace HXP7CELLSAux

open F16 F18 P7CELLS

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "period[" Q "]" => F16.Bicolouring.order (CoxFactor.chi Q) + 2
local notation "half[" Q "]" => period[Q] / 2
local notation "rot[" Q "," n "]" => Finset.image ((Rx (CoxFactor.chi Q))^[n])
local notation "refl[" Q "," w "," F "]" => Finset.image (Tmap (CoxFactor.chi Q) F w)

private theorem cpf_of_cpfY (Q : CoxFactor) (w : Q.G) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ CAP51K.cpfY Q w) : s ∈ cpf Q.cs Q.chi :=
  (Finset.mem_filter.mp hs).1

private theorem rotate_mem_cpf (Q : CoxFactor) (n : ℕ) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) : rot[Q, n] s ∈ cpf Q.cs Q.chi :=
  ((F56.Rot.iterate_rx_isSimpAut Q n).2 s (F56.Base.cpf_face_verts Q s hs)).mp hs

theorem rotate_mem_cpfY (Q : CoxFactor) (w : Q.G) (n : ℕ) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ CAP51K.cpfY Q w) : rot[Q, n] s ∈ CAP51K.cpfY Q w := by
  rw [CAP51K.cpfY, Finset.mem_filter] at hs ⊢
  refine ⟨rotate_mem_cpf Q n hs.1, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have hfix : act Q.cs (w * w) u = u := by
    change CPFVtx.mk u.root (CoxeterSystem.geometricRepresentation Q.cs (w * w) u.pt) = u
    rw [hs.2 u hu]
  have hcomm := F56.Rot.iterate_rx_act Q (w * w) n (F56.Base.cpf_face_verts Q s hs.1 hu)
  rw [hfix] at hcomm
  exact congrArg CPFVtx.pt hcomm.symm

private theorem vertex_mem_cpfY (Q : CoxFactor) (w : Q.G) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ CAP51K.cpfY Q w) {v : CPFVtx Q.B} (hv : v ∈ s) :
    v ∈ verts (CAP51K.cpfY Q w) := by
  apply (F18.JoinApi.mem_verts_iff _ _).mpr
  rw [CAP51K.cpfY, Finset.mem_filter] at hs ⊢
  refine ⟨(F18.JoinApi.mem_verts_iff _ _).mp (F56.Base.cpf_face_verts Q s hs.1 hv), ?_⟩
  intro u hu
  obtain rfl := Finset.mem_singleton.mp hu
  exact hs.2 _ hv

private theorem rotate_vertex_cpfY (Q : CoxFactor) (w : Q.G) (n : ℕ) {v : CPFVtx Q.B}
    (hv : v ∈ verts (CAP51K.cpfY Q w)) : (Rx Q.chi)^[n] v ∈ verts (CAP51K.cpfY Q w) := by
  apply (F18.JoinApi.mem_verts_iff _ _).mpr
  simpa only [Finset.image_singleton] using
    rotate_mem_cpfY Q w n ((F18.JoinApi.mem_verts_iff _ _).mp hv)

private theorem reflect_vertex_cpfY (Q : CoxFactor) (w : Q.G) (F : Refl) {v : CPFVtx Q.B}
    (hv : v ∈ verts (CAP51K.cpfY Q w)) : Tmap Q.chi F w v ∈ verts (CAP51K.cpfY Q w) := by
  apply (F18.JoinApi.mem_verts_iff _ _).mpr
  simpa only [Finset.image_singleton] using
    (CAP51K.unitProof_CAP51K Q F w).1 {v} ((F18.JoinApi.mem_verts_iff _ _).mp hv)

theorem cpfY_preservation (Q : CoxFactor) (w : Q.G) :
    (∀ F : Refl, ∀ s ∈ cpf Q.cs Q.chi, refl[Q, w, F] s = s → s ∈ CAP51K.cpfY Q w) ∧
    (∀ s ∈ CAP51K.cpfY Q w, s.image (Rx Q.chi) ∈ CAP51K.cpfY Q w) ∧
    (∀ F : Refl, ∀ s ∈ CAP51K.cpfY Q w, refl[Q, w, F] s ∈ CAP51K.cpfY Q w) := by
  refine ⟨?_, ?_, fun F => (CAP51K.unitProof_CAP51K Q F w).1⟩
  · intro F s hs hT
    rw [CAP51K.cpfY, Finset.mem_filter]
    refine ⟨hs, ?_⟩
    have maps {v : CPFVtx Q.B} (hv : v ∈ s) : Tmap Q.chi F w v ∈ s := by
      rw [← hT]
      exact Finset.mem_image_of_mem _ hv
    intro v hv
    have hwv := F56.Base.act_mem_verts Q w (F56.Base.cpf_face_verts Q s hs hv)
    have hsq : Tmap Q.chi F w (Tmap Q.chi F w v) = act Q.cs (w * w) v := by
      change Fx Q.chi F (act Q.cs w (Fx Q.chi F (act Q.cs w v))) = act Q.cs (w * w) v
      rw [← F56.Base.fx_act Q F w hwv, F56.Base.fx_fx Q F (F56.Base.act_mem_verts Q w hwv),
        F56.Base.act_mul Q w w v]
    have hvs : act Q.cs (w * w) v ∈ s := hsq ▸ maps (maps hv)
    exact congrArg CPFVtx.pt (F16.cpf_root_injOn Q.cs Q.chi s hs _ hvs v hv rfl)
  · intro s hs
    simpa only [Function.iterate_one] using rotate_mem_cpfY Q w 1 hs

private theorem tsr_vertex (Q : CoxFactor) (w : Q.G) {v : CPFVtx Q.B}
    (hv : v ∈ verts (CAP51K.cpfY Q w)) :
    Tmap Q.chi Refl.SR w v = Tmap Q.chi Refl.S w (Rx Q.chi v) := by
  have hsingle := (F18.JoinApi.mem_verts_iff _ _).mp hv
  have hv' := F56.Base.cpf_face_verts Q {v} (cpf_of_cpfY Q w hsingle) (Finset.mem_singleton_self v)
  change Sx Q.chi (Rx Q.chi (act Q.cs w v)) = Sx Q.chi (act Q.cs w (Rx Q.chi v))
  rw [F56.Rot.rx_act Q w hv']

private theorem rx_tsr_vertex (Q : CoxFactor) (w : Q.G) {v : CPFVtx Q.B}
    (hv : v ∈ verts (CAP51K.cpfY Q w)) :
    Rx Q.chi (Tmap Q.chi Refl.SR w v) = Tmap Q.chi Refl.S w v := by
  let S := Tmap Q.chi Refl.S w
  let U := Tmap Q.chi Refl.SR w
  have hu := reflect_vertex_cpfY Q w Refl.SR hv
  have hru : Rx Q.chi (U v) ∈ verts (CAP51K.cpfY Q w) := by
    simpa only [Function.iterate_one] using rotate_vertex_cpfY Q w 1 hu
  calc
    Rx Q.chi (U v) = S (S (Rx Q.chi (U v))) :=
      ((CAP51K.unitProof_CAP51K Q Refl.S w).2.1 _ hru).symm
    _ = S (U (U v)) := congrArg S (tsr_vertex Q w hu).symm
    _ = S v := congrArg S ((CAP51K.unitProof_CAP51K Q Refl.SR w).2.1 _ hv)

private theorem reflect_sandwich_vertex (Q : CoxFactor) (w : Q.G) (F : Refl) (n : ℕ)
    {v : CPFVtx Q.B} (hv : v ∈ verts (CAP51K.cpfY Q w)) :
    (Rx Q.chi)^[n] (Tmap Q.chi F w ((Rx Q.chi)^[n] v)) = Tmap Q.chi F w v := by
  have one {u : CPFVtx Q.B} (hu : u ∈ verts (CAP51K.cpfY Q w)) :
      Rx Q.chi (Tmap Q.chi F w (Rx Q.chi u)) = Tmap Q.chi F w u := by
    cases F with
    | S => exact (congrArg (Rx Q.chi) (tsr_vertex Q w hu).symm).trans (rx_tsr_vertex Q w hu)
    | SR =>
      have hr : Rx Q.chi u ∈ verts (CAP51K.cpfY Q w) := by
        simpa only [Function.iterate_one] using rotate_vertex_cpfY Q w 1 hu
      exact (rx_tsr_vertex Q w hr).trans (tsr_vertex Q w hu).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (Rx Q.chi) n v, Function.iterate_succ_apply,
      one (rotate_vertex_cpfY Q w n hv)]
    exact ih

private theorem rotate_add (Q : CoxFactor) (a b : ℕ) (s : Finset (CPFVtx Q.B)) :
    rot[Q, a] (rot[Q, b] s) = rot[Q, a + b] s := by
  rw [Finset.image_image, Function.iterate_add]

private theorem rotate_period (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) : rot[Q, period[Q]] s = s := by
  calc
    rot[Q, period[Q]] s = s.image id := Finset.image_congr fun v hv =>
      HXCAP52Aux.full_rotation Q (F56.Base.cpf_face_verts Q s hs hv)
    _ = s := by simp

private theorem rotate_mod (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (n : ℕ) : rot[Q, n % period[Q]] s = rot[Q, n] s := by
  have hmul (k : ℕ) : rot[Q, period[Q] * k] s = s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← rotate_add, rotate_period Q hs, ih]
  calc
    rot[Q, n % period[Q]] s =
        rot[Q, n % period[Q]] (rot[Q, period[Q] * (n / period[Q])] s) :=
      congrArg (rot[Q, n % period[Q]]) (hmul _).symm
    _ = rot[Q, n % period[Q] + period[Q] * (n / period[Q])] s := rotate_add Q _ _ _
    _ = rot[Q, n] s := by rw [Nat.mod_add_div]

private theorem rotate_injOn (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hne : s.Nonempty) :
    Set.InjOn (fun n => rot[Q, n] s) ↑(Finset.range period[Q]) := by
  have hstrict {a b : ℕ} (hab : a < b) (hb : b < period[Q]) : rot[Q, a] s ≠ rot[Q, b] s := by
    intro heq
    have hmove := HXCAP52Aux.short_rotation_face_ne Q
      (show 0 < b - a by omega) (show b - a < period[Q] by omega)
      (rotate_mem_cpf Q a hs) (hne.image ((Rx Q.chi)^[a]))
    apply hmove
    rw [rotate_add, show b - a + a = b by omega, heq]
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact (hstrict h (Finset.mem_range.mp hb) hab).elim
  · exact h
  · exact (hstrict h (Finset.mem_range.mp ha) hab.symm).elim

private theorem rotate_eq_iff (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hne : s.Nonempty) (a b : ℕ) :
    rot[Q, a] s = rot[Q, b] s ↔ a % period[Q] = b % period[Q] := by
  rw [← rotate_mod Q hs a, ← rotate_mod Q hs b]
  have hp : 0 < period[Q] := by omega
  exact ⟨rotate_injOn Q hs hne
    (Finset.mem_range.mpr (Nat.mod_lt a hp)) (Finset.mem_range.mpr (Nat.mod_lt b hp)),
    congrArg (fun n => rot[Q, n] s)⟩

private theorem mem_cell_iff (Q : CoxFactor) {s u : Finset (CPFVtx Q.B)} :
    u ∈ cell Q s ↔ ∃ n < period[Q], rot[Q, n] s = u := by
  simp only [cell, Finset.mem_image, Finset.mem_range]

private theorem mem_fixed_iff (Q : CoxFactor) (w : Q.G) (F : Refl) {s u : Finset (CPFVtx Q.B)} :
    u ∈ cellFixed Q w F s ↔ u ∈ cell Q s ∧ refl[Q, w, F] u = u := by
  rw [cellFixed, Finset.mem_filter]

private theorem rotate_mem_cell (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (n : ℕ) : rot[Q, n] s ∈ cell Q s :=
  (mem_cell_iff Q).mpr ⟨n % period[Q], Nat.mod_lt _ (by omega), rotate_mod Q hs n⟩

theorem cell_card (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hne : s.Nonempty) : (cell Q s).card = period[Q] := by
  change ((Finset.range period[Q]).image fun n => rot[Q, n] s).card = period[Q]
  rw [Finset.card_image_of_injOn (rotate_injOn Q hs hne), Finset.card_range]

private theorem cell_eq_of_mem (Q : CoxFactor) {s u : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hne : s.Nonempty) (hu : u ∈ cell Q s) : cell Q u = cell Q s := by
  obtain ⟨a, _, rfl⟩ := (mem_cell_iff Q).mp hu
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨b, _, rfl⟩ := (mem_cell_iff Q).mp hv
    rw [rotate_add]
    exact rotate_mem_cell Q hs _
  · rw [cell_card Q hs hne, cell_card Q (rotate_mem_cpf Q a hs) (hne.image _)]

private theorem cell_mem_cpfY (Q : CoxFactor) (w : Q.G) {s u : Finset (CPFVtx Q.B)}
    (hs : s ∈ CAP51K.cpfY Q w) (hne : s.Nonempty) (hu : u ∈ cell Q s) :
    u ∈ CAP51K.cpfY Q w ∧ u.Nonempty := by
  obtain ⟨a, _, rfl⟩ := (mem_cell_iff Q).mp hu
  exact ⟨rotate_mem_cpfY Q w a hs, hne.image _⟩

private theorem fixed_rotate_twice (Q : CoxFactor) (w : Q.G) (F : Refl) (b : ℕ)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w)
    (h : refl[Q, w, F] (rot[Q, b] s) = rot[Q, b] s) : refl[Q, w, F] s = rot[Q, b + b] s := by
  have hrel : rot[Q, b] (refl[Q, w, F] (rot[Q, b] s)) = refl[Q, w, F] s := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v hv => reflect_sandwich_vertex Q w F b (vertex_mem_cpfY Q w hs hv)
  rw [h, rotate_add] at hrel
  exact hrel.symm

private theorem half_add_half (Q : CoxFactor) (he : Even Q.chi.order) :
    half[Q] + half[Q] = period[Q] := by
  obtain ⟨k, hk⟩ := he
  omega

private theorem half_square_vertex (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order)
    {v : CPFVtx Q.B} (hv : v ∈ verts (CAP51K.cpfY Q w)) :
    (Rx Q.chi)^[half[Q]] ((Rx Q.chi)^[half[Q]] v) = v := by
  rw [← Function.iterate_add_apply, half_add_half Q he]
  have hsingle := (F18.JoinApi.mem_verts_iff _ _).mp hv
  exact HXCAP52Aux.full_rotation Q
    (F56.Base.cpf_face_verts Q {v} (cpf_of_cpfY Q w hsingle) (Finset.mem_singleton_self v))

private theorem half_commutes_vertex (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order)
    (F : Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (CAP51K.cpfY Q w)) :
    (Rx Q.chi)^[half[Q]] (Tmap Q.chi F w v) = Tmap Q.chi F w ((Rx Q.chi)^[half[Q]] v) := by
  calc
    _ = (Rx Q.chi)^[half[Q]] (Tmap Q.chi F w ((Rx Q.chi)^[half[Q]] ((Rx Q.chi)^[half[Q]] v))) := by
      rw [half_square_vertex Q w he hv]
    _ = _ := reflect_sandwich_vertex Q w F _ (rotate_vertex_cpfY Q w _ hv)

private theorem half_fixed (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order) (F : Refl)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w) (hf : refl[Q, w, F] s = s) :
    refl[Q, w, F] (rot[Q, half[Q]] s) = rot[Q, half[Q]] s := by
  calc
    refl[Q, w, F] (rot[Q, half[Q]] s) = rot[Q, half[Q]] (refl[Q, w, F] s) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun v hv => (half_commutes_vertex Q w he F (vertex_mem_cpfY Q w hs hv)).symm
    _ = rot[Q, half[Q]] s := by rw [hf]

private theorem half_ne (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) (hne : s.Nonempty) : rot[Q, half[Q]] s ≠ s :=
  HXCAP52Aux.short_rotation_face_ne Q (by omega) (by omega) hs hne

private theorem residues_lt_twice {n p : ℕ} (hn : n < p + p) :
    n % p = n ∨ (p ≤ n ∧ n % p = n - p) := by
  rcases lt_or_ge n p with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · exact Or.inr ⟨h, (Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (by omega))⟩

private theorem fixed_pair (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order) (F : Refl)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w) (hne : s.Nonempty)
    (hf : refl[Q, w, F] s = s) : cellFixed Q w F s = {s, rot[Q, half[Q]] s} := by
  have hcpf := cpf_of_cpfY Q w hs
  have he' := half_add_half Q he
  ext u
  rw [mem_fixed_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hfix⟩
    obtain ⟨b, hb, rfl⟩ := (mem_cell_iff Q).mp hu
    have h := (fixed_rotate_twice Q w F b hs hfix).symm.trans hf
    have hz : (b + b) % period[Q] = 0 := by
      simpa using (rotate_eq_iff Q hcpf hne (b + b) 0).mp (by simpa using h)
    rcases residues_lt_twice (show b + b < period[Q] + period[Q] by omega) with h0 | h1
    · left
      have hb0 : b = 0 := by omega
      simp [hb0]
    · right
      have hbmid : b = half[Q] := by omega
      rw [hbmid]
  · rintro (rfl | rfl)
    · exact ⟨by simpa using rotate_mem_cell Q hcpf 0, hf⟩
    · exact ⟨rotate_mem_cell Q hcpf _, half_fixed Q w he F hs hf⟩

private theorem no_sr_at_s_anchor (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w) (hne : s.Nonempty)
    (hf : refl[Q, w, Refl.S] s = s) : cellFixed Q w Refl.SR s = ∅ := by
  have hcpf := cpf_of_cpfY Q w hs
  have he' := half_add_half Q he
  have hrel : rot[Q, 1] (refl[Q, w, Refl.SR] s) = refl[Q, w, Refl.S] s := by
    rw [Function.iterate_one, Finset.image_image]
    exact Finset.image_congr fun v hv => rx_tsr_vertex Q w (vertex_mem_cpfY Q w hs hv)
  ext u
  simp only [Finset.notMem_empty, iff_false]
  intro hu
  obtain ⟨hu, hfix⟩ := (mem_fixed_iff Q w Refl.SR).mp hu
  obtain ⟨b, hb, rfl⟩ := (mem_cell_iff Q).mp hu
  have h := fixed_rotate_twice Q w Refl.SR b hs hfix
  have hodd : rot[Q, 1 + (b + b)] s = s := by
    rw [← rotate_add, ← h, hrel, hf]
  have hz : (1 + (b + b)) % period[Q] = 0 := by
    simpa using (rotate_eq_iff Q hcpf hne (1 + (b + b)) 0).mp (by simpa using hodd)
  rcases residues_lt_twice (show 1 + (b + b) < period[Q] + period[Q] by omega) with h0 | h1 <;> omega

theorem fixed_counts (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w) (hne : s.Nonempty) :
    (((cellFixed Q w Refl.S s).card = 2 ∧ (cellFixed Q w Refl.SR s).card = 0) ∨
      ((cellFixed Q w Refl.S s).card = 0 ∧ (cellFixed Q w Refl.SR s).card = 2) ∨
      ((cellFixed Q w Refl.S s).card = 0 ∧ (cellFixed Q w Refl.SR s).card = 0)) := by
  have hcpf := cpf_of_cpfY Q w hs
  have two (F : Refl) {u : Finset (CPFVtx Q.B)} (hu : u ∈ cellFixed Q w F s) :
      (cellFixed Q w F s).card = 2 := by
    obtain ⟨hc, hf⟩ := (mem_fixed_iff Q w F).mp hu
    obtain ⟨huY, huNe⟩ := cell_mem_cpfY Q w hs hne hc
    have hcell := cell_eq_of_mem Q hcpf hne hc
    have hp := fixed_pair Q w he F huY huNe hf
    rw [cellFixed, hcell] at hp
    rw [cellFixed, hp]
    exact Finset.card_pair (half_ne Q (cpf_of_cpfY Q w huY) huNe).symm
  by_cases hS : (cellFixed Q w Refl.S s).Nonempty
  · obtain ⟨u, hu⟩ := hS
    obtain ⟨hc, hf⟩ := (mem_fixed_iff Q w Refl.S).mp hu
    obtain ⟨huY, huNe⟩ := cell_mem_cpfY Q w hs hne hc
    have hcell := cell_eq_of_mem Q hcpf hne hc
    have hn := no_sr_at_s_anchor Q w he huY huNe hf
    rw [cellFixed, hcell] at hn
    exact Or.inl ⟨two Refl.S hu, by rw [cellFixed, hn, Finset.card_empty]⟩
  · have hzeroS : (cellFixed Q w Refl.S s).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    by_cases hSR : (cellFixed Q w Refl.SR s).Nonempty
    · obtain ⟨u, hu⟩ := hSR
      exact Or.inr (Or.inl ⟨hzeroS, two Refl.SR hu⟩)
    · exact Or.inr (Or.inr ⟨hzeroS,
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSR)⟩)

private theorem half_orbs (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order) (F : Refl)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w) :
    orbs (Tmap Q.chi F w) (rot[Q, half[Q]] s) = orbs (Tmap Q.chi F w) s := by
  let r := (Rx Q.chi)^[half[Q]]
  let t := Tmap Q.chi F w
  let pairOf (v : CPFVtx Q.B) : Finset (CPFVtx Q.B) := {v, t v}
  have himage : (s.image r).image pairOf = (s.image pairOf).image (Finset.image r) := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro v hv
    change ({r v, t (r v)} : Finset _) = ({v, t v} : Finset _).image r
    rw [Finset.image_insert, Finset.image_singleton,
      show r (t v) = t (r v) from half_commutes_vertex Q w he F (vertex_mem_cpfY Q w hs hv)]
  have hinvol (o : Finset (CPFVtx Q.B)) (ho : o ∈ s.image pairOf) : (o.image r).image r = o := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ho
    have hvY := vertex_mem_cpfY Q w hs hv
    change ((({v, t v} : Finset _).image r).image r) = {v, t v}
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [show r (r v) = v from half_square_vertex Q w he hvY,
      show r (r (t v)) = t v from half_square_vertex Q w he (reflect_vertex_cpfY Q w F hvY)]
  change ((s.image r).image pairOf).card = (s.image pairOf).card
  rw [himage]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact (hinvol a ha).symm.trans ((congrArg (Finset.image r) hab).trans (hinvol b hb))

theorem antipodal_fixed (Q : CoxFactor) (w : Q.G) (he : Even Q.chi.order)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ CAP51K.cpfY Q w) (hne : s.Nonempty)
    (F : Refl) (u : Finset (CPFVtx Q.B)) (hu : u ∈ cellFixed Q w F s) :
    rot[Q, half[Q]] u ∈ cellFixed Q w F s ∧ rot[Q, half[Q]] u ≠ u ∧
      orbs (Tmap Q.chi F w) (rot[Q, half[Q]] u) = orbs (Tmap Q.chi F w) u := by
  obtain ⟨hc, hf⟩ := (mem_fixed_iff Q w F).mp hu
  obtain ⟨huY, huNe⟩ := cell_mem_cpfY Q w hs hne hc
  have huCpf := cpf_of_cpfY Q w huY
  have hcell := cell_eq_of_mem Q (cpf_of_cpfY Q w hs) hne hc
  refine ⟨(mem_fixed_iff Q w F).mpr ⟨?_, half_fixed Q w he F huY hf⟩,
    half_ne Q huCpf huNe, half_orbs Q w he F huY⟩
  rw [← hcell]
  exact rotate_mem_cell Q huCpf _

theorem card_of_cpfY_cell (Q : CoxFactor) (w : Q.G) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ CAP51K.cpfY Q w) (hne : s.Nonempty) : (cell Q s).card = period[Q] :=
  cell_card Q (cpf_of_cpfY Q w hs) hne

end HXP7CELLSAux

theorem P7CELLS.unitProof_P7CELLS : P7CELLS.UNIT_P7CELLS := by
  intro Q he w
  refine ⟨HXP7CELLSAux.cpfY_preservation Q w, ?_⟩
  intro s hs hne
  exact ⟨HXP7CELLSAux.card_of_cpfY_cell Q w hs hne, HXP7CELLSAux.fixed_counts Q w he hs hne,
    HXP7CELLSAux.antipodal_fixed Q w he hs hne⟩
