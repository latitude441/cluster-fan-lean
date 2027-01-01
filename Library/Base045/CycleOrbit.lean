/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

namespace CycleOrbit

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Internal

variable {V : Type*} [LinearOrder V]

theorem val_finRotate {c : ℕ} (k : Fin c) : (finRotate c k).val = (k.val + 1) % c := by
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by have := k.pos; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last, Nat.mod_self]
  · have hk : k.val < n := Fin.val_lt_last h
    rw [Nat.mod_eq_of_lt (show k.val + 1 < n + 1 by omega)]

omit [LinearOrder V] in

theorem iterate_mem_part {c : ℕ} (U : Fin c → Finset V) (g : V → V)
    (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k)) (i : ℕ) :
    ∀ (k : Fin c), ∀ v ∈ U k, ∀ m : Fin c, m.val = (k.val + i) % c → g^[i] v ∈ U m := by
  induction i with
  | zero =>
    intro k v hv m hm
    have hmk : m = k := Fin.ext (by rw [hm, Nat.add_zero, Nat.mod_eq_of_lt k.isLt])
    rw [hmk, Function.iterate_zero_apply]
    exact hv
  | succ i ih =>
    intro k v hv m hm
    have hc : 0 < c := k.pos
    have h1 := ih k v hv ⟨(k.val + i) % c, Nat.mod_lt _ hc⟩ rfl
    have h2 := hgU _ _ h1
    have hm' : finRotate c ⟨(k.val + i) % c, Nat.mod_lt _ hc⟩ = m := by
      apply Fin.ext
      rw [val_finRotate, hm]
      show ((k.val + i) % c + 1) % c = (k.val + (i + 1)) % c
      rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [Function.iterate_succ_apply', ← hm']
    exact h2

omit [LinearOrder V] in
/-- a vertex lies in at most one of them. -/
theorem part_eq_of_mem {c : ℕ} (U : Fin c → Finset V)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k')) {k k' : Fin c} {v : V}
    (hk : v ∈ U k) (hk' : v ∈ U k') : k = k' := by
  by_contra h
  exact Finset.disjoint_left.1 (hdisj k k' h) hk hk'

theorem exists_part_of_mem (L : Finset (Finset V)) {c : ℕ} (U : Fin c → Finset V)
    (hcov : verts L = Finset.univ.biUnion U) {v : V} (hv : v ∈ verts L) : ∃ k, v ∈ U k := by
  rw [hcov, Finset.mem_biUnion] at hv
  obtain ⟨k, -, hk⟩ := hv
  exact ⟨k, hk⟩

theorem iterate_image_mem (L : Finset (Finset V)) (hL : IsComplex L) (g : V → V)
    (hg : IsSimpAut L g) (i : ℕ) : ∀ s ∈ L, s.image g^[i] ∈ L := by
  induction i with
  | zero =>
    intro s hs
    rw [Function.iterate_zero, Finset.image_id]
    exact hs
  | succ i ih =>
    intro s hs
    rw [Function.iterate_succ', ← Finset.image_image]
    exact (F18.JoinApi.isSimpAut_faces L g hL hg).1 _ (ih s hs)

theorem iterate_mem_verts (L : Finset (Finset V)) (g : V → V) (hg : IsSimpAut L g) (i : ℕ)
    {v : V} (hv : v ∈ verts L) : g^[i] v ∈ verts L :=
  hg.1.mapsTo.iterate i hv

theorem image_iterate_eq {g : V → V} {u : Finset V} (hu : u.image g = u) (i : ℕ) :
    u.image g^[i] = u := by
  induction i with
  | zero => rw [Function.iterate_zero, Finset.image_id]
  | succ i ih => rw [Function.iterate_succ', ← Finset.image_image, ih, hu]

theorem iterate_mem_of_image_eq {g : V → V} {u : Finset V} (hu : u.image g = u) (i : ℕ) {x : V}
    (hx : x ∈ u) : g^[i] x ∈ u := by
  have h := Finset.mem_image_of_mem g^[i] hx
  rwa [image_iterate_eq hu i] at h

/-- for a `g`-invariant set `u` of vertices of `L`,
`u ∩ U k = g^k (u ∩ U 0)`. -/
theorem inter_part_eq_image (L : Finset (Finset V)) {c : ℕ} (hc : 0 < c) (U : Fin c → Finset V)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k')) (hcov : verts L = Finset.univ.biUnion U)
    (g : V → V) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k))
    {u : Finset V} (hu : u ⊆ verts L) (hug : u.image g = u) (k : Fin c) :
    u ∩ U k = (u ∩ U ⟨0, hc⟩).image g^[k.val] := by
  ext w
  rw [Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨hwu, hwk⟩
    have hw' : w ∈ u.image g^[k.val] := by
      rw [image_iterate_eq hug]
      exact hwu
    obtain ⟨v, hvu, rfl⟩ := Finset.mem_image.1 hw'
    obtain ⟨m, hm⟩ := exists_part_of_mem L U hcov (hu hvu)
    have h1 := iterate_mem_part U g hgU k.val m v hm ⟨(m.val + k.val) % c, Nat.mod_lt _ hc⟩ rfl
    have h3 : (m.val + k.val) % c = k.val := congrArg Fin.val (part_eq_of_mem U hdisj h1 hwk)
    have hmc := m.isLt
    have hkc := k.isLt
    have h4 : m.val = 0 := by
      by_cases h : m.val + k.val < c
      · rw [Nat.mod_eq_of_lt h] at h3
        omega
      · have h5 : m.val + k.val - c < c := by omega
        rw [Nat.mod_eq_sub_mod (show m.val + k.val ≥ c by omega), Nat.mod_eq_of_lt h5] at h3
        omega
    have hm0 : m = ⟨0, hc⟩ := Fin.ext h4
    rw [hm0] at hm
    exact ⟨v, Finset.mem_inter.2 ⟨hvu, hm⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [Finset.mem_inter] at hv
    refine ⟨iterate_mem_of_image_eq hug _ hv.1, ?_⟩
    exact iterate_mem_part U g hgU k.val ⟨0, hc⟩ v hv.2 k
      (by show k.val = (0 + k.val) % c; rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt])

/-- for a `g`-invariant set `u` of vertices of `L`,
`u ∈ L ↔ u ∩ U 0 ∈ L` (`hjoin`, and `g^k` maps faces to faces). -/
theorem mem_iff_inter_part (L : Finset (Finset V)) (hL : IsComplex L) {c : ℕ} (hc : 0 < c)
    (U : Fin c → Finset V) (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k'))
    (hcov : verts L = Finset.univ.biUnion U) (hjoin : ∀ s ⊆ verts L, s ∈ L ↔ ∀ k, s ∩ U k ∈ L)
    (g : V → V) (hg : IsSimpAut L g) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k))
    {u : Finset V} (hu : u ⊆ verts L) (hug : u.image g = u) :
    u ∈ L ↔ u ∩ U ⟨0, hc⟩ ∈ L := by
  constructor
  · intro h
    exact hL.2 u h _ Finset.inter_subset_left
  · intro h
    rw [hjoin u hu]
    intro k
    rw [inter_part_eq_image L hc U hdisj hcov g hgU hu hug k]
    exact iterate_image_mem L hL g hg k.val _ h

theorem inter_part_nonempty (L : Finset (Finset V)) {c : ℕ} (hc : 0 < c) (U : Fin c → Finset V)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k')) (hcov : verts L = Finset.univ.biUnion U)
    (g : V → V) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k))
    {u : Finset V} (hu : u ⊆ verts L) (hug : u.image g = u) (hne : u.Nonempty) :
    (u ∩ U ⟨0, hc⟩).Nonempty := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨m, hm⟩ := exists_part_of_mem L U hcov (hu hv)
  have h : v ∈ u ∩ U m := Finset.mem_inter.2 ⟨hv, hm⟩
  rw [inter_part_eq_image L hc U hdisj hcov g hgU hu hug m] at h
  obtain ⟨x, hx, -⟩ := Finset.mem_image.1 h
  exact ⟨x, hx⟩

theorem inter_part_image_eq {c : ℕ} (hc : 0 < c) (U : Fin c → Finset V) (g : V → V)
    (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k)) {u : Finset V} (hug : u.image g = u) :
    (u ∩ U ⟨0, hc⟩).image g^[c] = u ∩ U ⟨0, hc⟩ := by
  apply F16.OrbitApi.image_eq_of_subset (image_iterate_eq hug c) Finset.inter_subset_left
  intro x hx
  rw [Finset.mem_inter] at hx ⊢
  refine ⟨iterate_mem_of_image_eq hug c hx.1, ?_⟩
  exact iterate_mem_part U g hgU c ⟨0, hc⟩ x hx.2 ⟨0, hc⟩
    (by show 0 = (0 + c) % c; rw [Nat.zero_add, Nat.mod_self])

/-- for `t ⊆ U 0`, `⋃_{i<c} g^i(t)` meets `U 0` exactly in `t`. -/
theorem orbit_inter_part {c : ℕ} (hc : 0 < c) (U : Fin c → Finset V)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k')) (g : V → V)
    (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k)) {t : Finset V} (ht : t ⊆ U ⟨0, hc⟩) :
    ((Finset.range c).biUnion fun i => t.image g^[i]) ∩ U ⟨0, hc⟩ = t := by
  ext x
  rw [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, hi, hx⟩, hx0⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    have h1 := iterate_mem_part U g hgU i ⟨0, hc⟩ y (ht hy) ⟨i, hi⟩
      (by show i = (0 + i) % c; rw [Nat.zero_add, Nat.mod_eq_of_lt hi])
    have h2 : i = 0 := congrArg Fin.val (part_eq_of_mem U hdisj h1 hx0)
    subst h2
    rw [Function.iterate_zero_apply]
    exact hy
  · intro hx
    refine ⟨⟨0, Finset.mem_range.2 hc, ?_⟩, ht hx⟩
    rw [Function.iterate_zero, Finset.image_id]
    exact hx

theorem orbit_image_eq {c : ℕ} (hc : 0 < c) (g : V → V) {t : Finset V} (ht : t.image g^[c] = t) :
    ((Finset.range c).biUnion fun i => t.image g^[i]).image g =
      (Finset.range c).biUnion fun i => t.image g^[i] := by
  ext x
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨i, hi, z, hz, rfl⟩, rfl⟩
    by_cases h : i + 1 < c
    · exact ⟨i + 1, h, z, hz, Function.iterate_succ_apply' g i z⟩
    · have hic : i + 1 = c := by omega
      have hz' : g^[c] z ∈ t := by
        rw [← ht]
        exact Finset.mem_image_of_mem _ hz
      refine ⟨0, hc, g^[c] z, hz', ?_⟩
      rw [Function.iterate_zero_apply, ← hic, Function.iterate_succ_apply']
  · rintro ⟨i, hi, z, hz, rfl⟩
    cases i with
    | zero =>
      have hz' : z ∈ t.image g^[c] := by
        rw [ht]
        exact hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz'
      refine ⟨g^[c - 1] w, ⟨c - 1, by omega, w, hw, rfl⟩, ?_⟩
      rw [Function.iterate_zero_apply]
      have hc1 : c - 1 + 1 = c := by omega
      calc g (g^[c - 1] w) = g^[c - 1 + 1] w := (Function.iterate_succ_apply' g (c - 1) w).symm
        _ = g^[c] w := by rw [hc1]
    | succ j =>
      exact ⟨g^[j] z, ⟨j, by omega, z, hz, rfl⟩, (Function.iterate_succ_apply' g j z).symm⟩

theorem inter_mem_atoms (L : Finset (Finset V)) (hL : IsComplex L) {c : ℕ} (hc : 0 < c)
    (U : Fin c → Finset V) (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k'))
    (hcov : verts L = Finset.univ.biUnion U)
    (g : V → V) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k))
    {a : Finset V} (ha : a ∈ atoms L g) :
    a ∩ U ⟨0, hc⟩ ∈ atoms (induced L (U ⟨0, hc⟩)) g^[c] := by
  obtain ⟨haL, hane, hag, hamin⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
  have hav : a ⊆ verts L := F18.JoinApi.face_subset_verts L hL a haL
  rw [F16.OrbitApi.mem_atoms_iff]
  refine ⟨?_, inter_part_nonempty L hc U hdisj hcov g hgU hav hag hane,
    inter_part_image_eq hc U g hgU hag, ?_⟩
  · unfold F1.induced
    rw [Finset.mem_filter]
    exact ⟨hL.2 a haL _ Finset.inter_subset_left, Finset.inter_subset_right⟩
  · intro t ht hta htne htg
    unfold F1.induced at ht
    rw [Finset.mem_filter] at ht
    have hsub : ((Finset.range c).biUnion fun i => t.image g^[i]) ⊆ a := by
      intro x hx
      obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact iterate_mem_of_image_eq hag i (Finset.inter_subset_left (hta hy))
    have hne : ((Finset.range c).biUnion fun i => t.image g^[i]).Nonempty := by
      obtain ⟨x, hx⟩ := htne
      refine ⟨x, Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 hc, ?_⟩⟩
      rw [Function.iterate_zero, Finset.image_id]
      exact hx
    have heq := hamin _ (hL.2 a haL _ hsub) hsub hne (orbit_image_eq hc g htg)
    rw [← heq]
    exact (orbit_inter_part hc U hdisj g hgU ht.2).symm

theorem exists_atom_inter (L : Finset (Finset V)) (hL : IsComplex L) {c : ℕ} (hc : 0 < c)
    (U : Fin c → Finset V) (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k'))
    (hcov : verts L = Finset.univ.biUnion U) (hjoin : ∀ s ⊆ verts L, s ∈ L ↔ ∀ k, s ∩ U k ∈ L)
    (g : V → V) (hg : IsSimpAut L g) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k))
    {b : Finset V} (hb : b ∈ atoms (induced L (U ⟨0, hc⟩)) g^[c]) :
    ∃ a ∈ atoms L g, a ∩ U ⟨0, hc⟩ = b := by
  obtain ⟨hbL0, hbne, hbg, hbmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hb
  unfold F1.induced at hbL0
  rw [Finset.mem_filter] at hbL0
  obtain ⟨hbL, hb0⟩ := hbL0
  have hbv : b ⊆ verts L := F18.JoinApi.face_subset_verts L hL b hbL
  have hav : ((Finset.range c).biUnion fun i => b.image g^[i]) ⊆ verts L := by
    intro x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact iterate_mem_verts L g hg i (hbv hy)
  have hag := orbit_image_eq hc g hbg
  have hab := orbit_inter_part hc U hdisj g hgU hb0
  refine ⟨(Finset.range c).biUnion fun i => b.image g^[i], ?_, hab⟩
  rw [F16.OrbitApi.mem_atoms_iff]
  refine ⟨?_, ?_, hag, ?_⟩
  · rw [mem_iff_inter_part L hL hc U hdisj hcov hjoin g hg hgU hav hag, hab]
    exact hbL
  · obtain ⟨x, hx⟩ := hbne
    refine ⟨x, Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 hc, ?_⟩⟩
    rw [Function.iterate_zero, Finset.image_id]
    exact hx
  · intro t ht hta htne htg
    have htv : t ⊆ verts L := F18.JoinApi.face_subset_verts L hL t ht
    have h1 : t ∩ U ⟨0, hc⟩ = b := by
      apply hbmin
      · unfold F1.induced
        rw [Finset.mem_filter]
        exact ⟨hL.2 t ht _ Finset.inter_subset_left, Finset.inter_subset_right⟩
      · intro x hx
        rw [Finset.mem_inter] at hx
        have key : x ∈ ((Finset.range c).biUnion fun i => b.image g^[i]) ∩ U ⟨0, hc⟩ :=
          Finset.mem_inter.2 ⟨hta hx.1, hx.2⟩
        rwa [hab] at key
      · exact inter_part_nonempty L hc U hdisj hcov g hgU htv htg htne
      · exact inter_part_image_eq hc U g hgU htg
    apply Finset.Subset.antisymm hta
    intro x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← h1] at hy
    exact iterate_mem_of_image_eq htg i (Finset.inter_subset_left hy)

end Internal

section Exports

variable {V : Type*} [LinearOrder V]

/-- count 1; then
`O_g(L) ≅ O_{g^c}(L[U 0])` (`h_Cy = g^c` restricted to `V_{j_Cy} = U 0`). -/
theorem orbitC_cycle (L : Finset (Finset V)) (hL : IsComplex L) {c : ℕ} (hc : 0 < c) (U : Fin c → Finset V)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k'))
    (hcov : verts L = Finset.univ.biUnion U)
    (hjoin : ∀ s ⊆ verts L, s ∈ L ↔ ∀ k, s ∩ U k ∈ L)
    (g : V → V) (hg : IsSimpAut L g) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k)) :
    SimpIso (orbitC L g) (orbitC (induced L (U ⟨0, hc⟩)) g^[c]) := by
  have hL0 : IsComplex (induced L (U ⟨0, hc⟩)) := by
    unfold F1.induced
    refine ⟨Finset.mem_filter.2 ⟨hL.1, Finset.empty_subset _⟩, fun s hs t hts => ?_⟩
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hL.2 s hs.1 t hts, hts.trans hs.2⟩
  have hinj : Set.InjOn (fun a => a ∩ U ⟨0, hc⟩) ↑(atoms L g) := by
    intro a ha a' ha' h
    rw [Finset.mem_coe] at ha ha'
    obtain ⟨haL, hane, hag, -⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
    obtain ⟨v, hv⟩ := inter_part_nonempty L hc U hdisj hcov g hgU
      (F18.JoinApi.face_subset_verts L hL a haL) hag hane
    have h' : a ∩ U ⟨0, hc⟩ = a' ∩ U ⟨0, hc⟩ := h
    have hv' : v ∈ a' ∩ U ⟨0, hc⟩ := by
      rw [← h']
      exact hv
    exact F16.OrbitApi.atom_eq_of_mem hL ha ha' (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hv').1
  have hface : ∀ A ⊆ atoms L g, (A.biUnion id ∈ L ↔
      (A.image fun a => a ∩ U ⟨0, hc⟩).biUnion id ∈ induced L (U ⟨0, hc⟩)) := by
    intro A hA
    have hAv : A.biUnion id ⊆ verts L := by
      intro x hx
      obtain ⟨a, haA, hxa⟩ := Finset.mem_biUnion.1 hx
      exact F18.JoinApi.face_subset_verts L hL a (F16.atoms_spec L g a (hA haA)).1 hxa
    have hAg : (A.biUnion id).image g = A.biUnion id := by
      rw [Finset.biUnion_image]
      apply Finset.biUnion_congr rfl
      intro a haA
      exact (F16.atoms_spec L g a (hA haA)).2.2
    have himg : (A.image fun a => a ∩ U ⟨0, hc⟩).biUnion id = A.biUnion id ∩ U ⟨0, hc⟩ := by
      rw [Finset.image_biUnion, Finset.biUnion_inter]
      rfl
    rw [himg, mem_iff_inter_part L hL hc U hdisj hcov hjoin g hg hgU hAv hAg]
    unfold F1.induced
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h, Finset.inter_subset_right⟩, fun h => h.1⟩
  have h := F18.JoinApi.simpIso_orbitC_of_atoms L g (induced L (U ⟨0, hc⟩)) g^[c] hL hL0
    (fun _ => True) (fun a => a ∩ U ⟨0, hc⟩) hinj
    (fun a ha => ⟨inter_mem_atoms L hL hc U hdisj hcov g hgU ha, trivial⟩)
    (fun b hb _ => exists_atom_inter L hL hc U hdisj hcov hjoin g hg hgU hb) hface
  convert h using 1
  exact Eq.symm (Finset.filter_true_of_mem fun A _ a _ => trivial)

end Exports

end CycleOrbit

end F45
