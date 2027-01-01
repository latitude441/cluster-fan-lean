/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base018.JoinApi
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

namespace PieceSwap

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem mem_atoms_iff {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) (s : Finset V) :
    s ∈ atoms Y T ↔ s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧
      ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s := by
  unfold atoms
  rw [Finset.mem_filter]

/-- The `W` action of a factor is injective on vertices. -/
theorem act_injective {B G : Type} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G) (u : G) :
    Function.Injective (act cs u) := by
  have key : ∀ x : CPFVtx B, act cs u⁻¹ (act cs u x) = x := by
    intro x
    change CPFVtx.mk x.root (F16.CoxeterSystem.geometricRepresentation cs u⁻¹
      (F16.CoxeterSystem.geometricRepresentation cs u x.pt)) = x
    rw [Representation.inv_self_apply]
  intro v w h
  have h2 : act cs u⁻¹ (act cs u v) = act cs u⁻¹ (act cs u w) := congrArg _ h
  rwa [key, key] at h2

theorem dact_one {B : Type} : dact (1 : Equiv.Perm B) = id := by
  funext v
  simp only [dact, Equiv.Perm.coe_one, Finsupp.mapDomain_id, id]

theorem pieceT_none_one (Q : CoxFactor) (u : Q.G) : pieceT Q none u 1 = act Q.cs u := by
  funext v
  simp only [pieceT, FxO, dact_one, Function.comp_apply, id]

section Fibres

variable {B W : Type} [Group W] (pres : ParaPres B W)

def fe (j : Fin pres.r) : CPFVtx (pres.Q j).B ↪ PVtx pres :=
  ⟨fun v => toLex ⟨j, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (toLex.injective h)).2⟩

/-- The fibre over factor `j` of a set of vertices of `CPF(P)` (`Finset.preimage`, no casts). -/
noncomputable def fibAt (s : Finset (PVtx pres)) (j : Fin pres.r) : Finset (CPFVtx (pres.Q j).B) :=
  s.preimage (fe pres j) (fe pres j).injective.injOn

theorem mem_fibAt (s : Finset (PVtx pres)) (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) :
    v ∈ fibAt pres s j ↔ fe pres j v ∈ s :=
  Finset.mem_preimage

theorem fe_mem_map (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B)) (v : CPFVtx (pres.Q j).B) :
    fe pres j v ∈ a.map (fe pres j) ↔ v ∈ a :=
  Finset.mem_map' _

theorem fibAt_map_self (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B)) :
    fibAt pres (a.map (fe pres j)) j = a := by
  ext v
  rw [mem_fibAt, fe_mem_map]

theorem fibAt_eq_empty (s : Finset (PVtx pres)) (i : Fin pres.r) (h : ∀ x ∈ s, (ofLex x).1 ≠ i) :
    fibAt pres s i = ∅ := by
  ext v
  rw [mem_fibAt]
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  exact h _ hv rfl

theorem fibAt_union (s t : Finset (PVtx pres)) (i : Fin pres.r) :
    fibAt pres (s ∪ t) i = fibAt pres s i ∪ fibAt pres t i := by
  ext v
  rw [Finset.mem_union, mem_fibAt, mem_fibAt, mem_fibAt, Finset.mem_union]

theorem fibAt_mono {s t : Finset (PVtx pres)} (h : s ⊆ t) (i : Fin pres.r) :
    fibAt pres s i ⊆ fibAt pres t i := by
  intro v hv
  rw [mem_fibAt] at hv ⊢
  exact h hv

/-- Faces of `CPF(P)`, fibrewise (from `JoinApi.mem_joinF_iff`). -/
theorem mem_cpfP_iff (s : Finset (PVtx pres)) :
    s ∈ cpfP pres ↔ ∀ i, fibAt pres s i ∈ cpf (pres.Q i).cs (pres.Q i).chi := by
  refine (JoinApi.mem_joinF_iff (fun i => cpf (pres.Q i).cs (pres.Q i).chi) s).trans ?_
  constructor
  · intro H i
    obtain ⟨t, ht, hst⟩ := H i
    have e : fibAt pres s i = t := by
      ext v
      rw [mem_fibAt]
      exact hst v
    rw [e]
    exact ht
  · intro H i
    exact ⟨fibAt pres s i, H i, fun v => (mem_fibAt pres s i v).symm⟩

theorem isComplex_cpfP : IsComplex (cpfP pres) :=
  JoinApi.joinF_isComplex _ fun i => cpf_isComplex (pres.Q i).cs (pres.Q i).chi

theorem fe_mem_verts (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) :
    fe pres j v ∈ verts (cpfP pres) ↔ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
  JoinApi.mem_verts_joinF (fun i => cpf (pres.Q i).cs (pres.Q i).chi)
    (fun i => cpf_isComplex (pres.Q i).cs (pres.Q i).chi) j v

theorem map_fe_mem_cpfP (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B))
    (ha : a ∈ cpf (pres.Q j).cs (pres.Q j).chi) : a.map (fe pres j) ∈ cpfP pres := by
  rw [mem_cpfP_iff]
  intro i
  by_cases hi : i = j
  · subst hi
    rw [fibAt_map_self]
    exact ha
  · rw [fibAt_eq_empty]
    · exact (cpf_isComplex _ _).1
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨v, -, rfl⟩ := hx
      exact fun h => hi h.symm

theorem fibIdx_subset_iff (s : Finset (PVtx pres)) (j k : Fin pres.r) :
    fibIdx s ⊆ {j, k} ↔ ∀ x ∈ s, (ofLex x).1 = j ∨ (ofLex x).1 = k := by
  unfold fibIdx
  rw [Finset.image_subset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]

end Fibres
section Swap

variable {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
  (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G)

/-- `φ a = e_j(a) ∪ T(e_j(a))` (the atom map of the swapped pair). -/
noncomputable def phi (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B)) : Finset (PVtx pres) :=
  a.map (fe pres j) ∪ (a.map (fe pres j)).image T

theorem mem_phi (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B)) (x : PVtx pres) :
    x ∈ phi pres T j a ↔ (∃ v ∈ a, fe pres j v = x) ∨ ∃ v ∈ a, T (fe pres j v) = x := by
  unfold phi
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · rw [Finset.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact Or.inr ⟨v, hv, rfl⟩
  · rintro (h | ⟨v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fe pres j v, Finset.mem_map_of_mem _ hv, rfl⟩

theorem phi_empty (j : Fin pres.r) : phi pres T j ∅ = ∅ := by
  simp only [phi, Finset.map_empty, Finset.image_empty, Finset.union_empty]

theorem T_fe_fst (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1) (j : Fin pres.r)
    (v : CPFVtx (pres.Q j).B) (hv : v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi)) :
    (ofLex (T (fe pres j v))).1 = π j :=
  hA0 _ ((fe_mem_verts pres j v).mpr hv)

theorem T_T_fe (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (j : Fin pres.r)
    (v : CPFVtx (pres.Q j).B) (hv : v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi)) :
    T (T (fe pres j v)) = fe pres j (act (pres.Q j).cs (g2 j) v) :=
  hA2 _ ((fe_mem_verts pres j v).mpr hv)

theorem fibAt_phi_self (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (hj : π j ≠ j) (a : Finset (CPFVtx (pres.Q j).B))
    (ha : a ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi)) : fibAt pres (phi pres T j a) j = a := by
  unfold phi
  rw [fibAt_union, fibAt_map_self, fibAt_eq_empty, Finset.union_empty]
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Finset.mem_map] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  rw [T_fe_fst pres T π hA0 j v (ha hv)]
  exact hj

theorem fst_of_mem_phi (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B))
    (ha : a ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi)) (x : PVtx pres) (hx : x ∈ phi pres T j a) :
    (ofLex x).1 = j ∨ (ofLex x).1 = π j := by
  rw [mem_phi] at hx
  rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (T_fe_fst pres T π hA0 j v (ha hv))

theorem phi_mem (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (hj : π j ≠ j) (a : Finset (CPFVtx (pres.Q j).B))
    (ha : a ∈ cpf (pres.Q j).cs (pres.Q j).chi) : phi pres T j a ∈ cpfP pres := by
  have hav : a ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi) := cpf_face_subset_verts _ _ a ha
  have h1 : a.map (fe pres j) ∈ cpfP pres := map_fe_mem_cpfP pres j a ha
  have h2 : (a.map (fe pres j)).image T ∈ cpfP pres :=
    (JoinApi.isSimpAut_faces (cpfP pres) T (isComplex_cpfP pres) hT).1 _ h1
  rw [mem_cpfP_iff]
  intro i
  unfold phi
  rw [fibAt_union]
  by_cases hi : i = j
  · rw [fibAt_eq_empty pres ((a.map (fe pres j)).image T) i, Finset.union_empty]
    · exact (mem_cpfP_iff pres _).mp h1 i
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Finset.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      rw [T_fe_fst pres T π hA0 j v (hav hv), hi]
      exact hj
  · rw [fibAt_eq_empty pres (a.map (fe pres j)) i, Finset.empty_union]
    · exact (mem_cpfP_iff pres _).mp h2 i
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨v, -, rfl⟩ := hx
      exact fun h => hi h.symm

theorem phi_image (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (j : Fin pres.r) (a : Finset (CPFVtx (pres.Q j).B))
    (ha : a ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi))
    (hU : a.image (act (pres.Q j).cs (g2 j)) = a) :
    (phi pres T j a).image T = phi pres T j a := by
  ext x
  rw [Finset.mem_image, mem_phi]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_phi] at hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
    · left
      refine ⟨act (pres.Q j).cs (g2 j) v, ?_, ?_⟩
      · rw [← hU]
        exact Finset.mem_image_of_mem _ hv
      · exact (T_T_fe pres T g2 hA2 j v (ha hv)).symm
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · rw [← hU, Finset.mem_image] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      refine ⟨T (fe pres j w), ?_, ?_⟩
      · rw [mem_phi]
        exact Or.inr ⟨w, hw, rfl⟩
      · exact T_T_fe pres T g2 hA2 j w (ha hw)
    · exact ⟨fe pres j v, (mem_phi pres T j a _).mpr (Or.inl ⟨v, hv, rfl⟩), rfl⟩

theorem eq_phi_of_inv
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (j : Fin pres.r) (hj : π j ≠ j) (t : Finset (PVtx pres)) (ht : t ∈ cpfP pres)
    (htT : t.image T = t) (hfib : ∀ x ∈ t, (ofLex x).1 = j ∨ (ofLex x).1 = π j) :
    t = phi pres T j (fibAt pres t j) ∧
      (fibAt pres t j).image (act (pres.Q j).cs (g2 j)) = fibAt pres t j := by
  have htv : t ⊆ verts (cpfP pres) := JoinApi.face_subset_verts _ (isComplex_cpfP pres) t ht
  have hTt : ∀ x ∈ t, T x ∈ t := fun x hx => htT ▸ Finset.mem_image_of_mem T hx
  constructor
  · ext x
    rw [mem_phi]
    constructor
    · intro hx
      rcases hfib x hx with h | h
      · left
        obtain ⟨i, w⟩ := x
        change i = j at h
        subst h
        exact ⟨w, (mem_fibAt pres t _ w).mpr hx, rfl⟩
      · right
        rw [← htT, Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rcases hfib y hy with h' | h'
        · obtain ⟨i, w⟩ := y
          change i = j at h'
          subst h'
          exact ⟨w, (mem_fibAt pres t _ w).mpr hy, rfl⟩
        · exfalso
          have h1 : (ofLex (T y)).1 = π (ofLex y).1 := hA0 y (htv hy)
          rw [h, h'] at h1
          exact hj (π.injective h1).symm
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact (mem_fibAt pres t j v).mp hv
      · exact hTt _ ((mem_fibAt pres t j v).mp hv)
  · have hsub : (fibAt pres t j).image (act (pres.Q j).cs (g2 j)) ⊆ fibAt pres t j := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [mem_fibAt] at hv ⊢
      have hvv : v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) := (fe_mem_verts pres j v).mp (htv hv)
      rw [← T_T_fe pres T g2 hA2 j v hvv]
      exact hTt _ (hTt _ hv)
    exact Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective _ (act_injective (pres.Q j).cs (g2 j))).ge

/-- `hinj`: `φ` is injective on the atoms of `(CPF(P_j), q)`. -/
theorem phi_injOn (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (hj : π j ≠ j) :
    Set.InjOn (phi pres T j) ↑(atoms (cpf (pres.Q j).cs (pres.Q j).chi) (act (pres.Q j).cs (g2 j))) := by
  intro a ha b hb hab
  have ha' : a ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
    cpf_face_subset_verts _ _ a (atoms_spec _ _ a ha).1
  have hb' : b ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
    cpf_face_subset_verts _ _ b (atoms_spec _ _ b hb).1
  calc a = fibAt pres (phi pres T j a) j := (fibAt_phi_self pres T π hA0 j hj a ha').symm
    _ = fibAt pres (phi pres T j b) j := by rw [hab]
    _ = b := fibAt_phi_self pres T π hA0 j hj b hb'

/-- `hmaps`: `φ` maps atoms of `(CPF(P_j), q)` to atoms of `(CPF(P), T)` over `{j, π j}`. -/
theorem phi_mem_atoms (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (j : Fin pres.r) (hj : π j ≠ j) (a : Finset (CPFVtx (pres.Q j).B))
    (ha : a ∈ atoms (cpf (pres.Q j).cs (pres.Q j).chi) (act (pres.Q j).cs (g2 j))) :
    phi pres T j a ∈ atoms (cpfP pres) T ∧ fibIdx (phi pres T j a) ⊆ {j, π j} := by
  rw [mem_atoms_iff] at ha
  obtain ⟨haY, hane, haU, hamin⟩ := ha
  have hav : a ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi) := cpf_face_subset_verts _ _ a haY
  refine ⟨?_, ?_⟩
  · rw [mem_atoms_iff]
    refine ⟨phi_mem pres T π hT hA0 j hj a haY, ?_, phi_image pres T g2 hA2 j a hav haU, ?_⟩
    · obtain ⟨v, hv⟩ := hane
      exact ⟨fe pres j v, (mem_phi pres T j a _).mpr (Or.inl ⟨v, hv, rfl⟩)⟩
    · intro t ht hsub hne htT
      have hfib : ∀ x ∈ t, (ofLex x).1 = j ∨ (ofLex x).1 = π j :=
        fun x hx => fst_of_mem_phi pres T π hA0 j a hav x (hsub hx)
      obtain ⟨heq, hinv⟩ := eq_phi_of_inv pres T π g2 hA0 hA2 j hj t ht htT hfib
      have hsubA : fibAt pres t j ⊆ a := by
        have h := fibAt_mono pres hsub j
        rwa [fibAt_phi_self pres T π hA0 j hj a hav] at h
      have hY' : fibAt pres t j ∈ cpf (pres.Q j).cs (pres.Q j).chi := (mem_cpfP_iff pres t).mp ht j
      have hne' : (fibAt pres t j).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hne.ne_empty
        rw [heq, h0, phi_empty]
      have hfa : fibAt pres t j = a := hamin _ hY' hsubA hne' hinv
      calc t = phi pres T j (fibAt pres t j) := heq
        _ = phi pres T j a := by rw [hfa]
  · rw [fibIdx_subset_iff]
    exact fun x hx => fst_of_mem_phi pres T π hA0 j a hav x hx

/-- `hsurj`: every atom of `(CPF(P), T)` over `{j, π j}` is `φ` of an atom of `(CPF(P_j), q)`. -/
theorem exists_phi_eq (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (j : Fin pres.r) (hj : π j ≠ j) (a' : Finset (PVtx pres)) (ha' : a' ∈ atoms (cpfP pres) T)
    (hP : fibIdx a' ⊆ {j, π j}) :
    ∃ a ∈ atoms (cpf (pres.Q j).cs (pres.Q j).chi) (act (pres.Q j).cs (g2 j)), phi pres T j a = a' := by
  rw [mem_atoms_iff] at ha'
  obtain ⟨ha'X, hne, hTa, hmin⟩ := ha'
  rw [fibIdx_subset_iff] at hP
  obtain ⟨heq, hinv⟩ := eq_phi_of_inv pres T π g2 hA0 hA2 j hj a' ha'X hTa hP
  refine ⟨fibAt pres a' j, ?_, heq.symm⟩
  have hY : fibAt pres a' j ∈ cpf (pres.Q j).cs (pres.Q j).chi := (mem_cpfP_iff pres a').mp ha'X j
  rw [mem_atoms_iff]
  refine ⟨hY, ?_, hinv, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hne.ne_empty
    rw [heq, h0, phi_empty]
  · intro s hs hsub hsne hsU
    have hsv : s ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi) := cpf_face_subset_verts _ _ s hs
    have h1 : phi pres T j s ∈ cpfP pres := phi_mem pres T π hT hA0 j hj s hs
    have h2 : (phi pres T j s).image T = phi pres T j s := phi_image pres T g2 hA2 j s hsv hsU
    have h3 : phi pres T j s ⊆ a' := by
      intro x hx
      rw [mem_phi] at hx
      rw [heq, mem_phi]
      rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Or.inl ⟨v, hsub hv, rfl⟩
      · exact Or.inr ⟨v, hsub hv, rfl⟩
    have h4 : (phi pres T j s).Nonempty := by
      obtain ⟨v, hv⟩ := hsne
      exact ⟨fe pres j v, (mem_phi pres T j s _).mpr (Or.inl ⟨v, hv, rfl⟩)⟩
    have h5 : phi pres T j s = a' := hmin _ h1 h3 h4 h2
    calc s = fibAt pres (phi pres T j s) j := (fibAt_phi_self pres T π hA0 j hj s hsv).symm
      _ = fibAt pres a' j := by rw [h5]

/-- `hface`: unions of atoms are faces on both sides at once (`⋃ φ(A) = φ(⋃ A)`). -/
theorem face_iff (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (hj : π j ≠ j) (A : Finset (Finset (CPFVtx (pres.Q j).B)))
    (hA : A ⊆ atoms (cpf (pres.Q j).cs (pres.Q j).chi) (act (pres.Q j).cs (g2 j))) :
    A.biUnion id ∈ cpf (pres.Q j).cs (pres.Q j).chi ↔
      (A.image (phi pres T j)).biUnion id ∈ cpfP pres := by
  have hsv : A.biUnion id ⊆ verts (cpf (pres.Q j).cs (pres.Q j).chi) := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨a, haA, hva⟩ := hv
    exact cpf_face_subset_verts _ _ a (atoms_spec _ _ a (hA haA)).1 hva
  have hunion : (A.image (phi pres T j)).biUnion id = phi pres T j (A.biUnion id) := by
    ext x
    rw [Finset.mem_biUnion, mem_phi]
    constructor
    · rintro ⟨b, hb, hxb⟩
      rw [Finset.mem_image] at hb
      obtain ⟨a, haA, rfl⟩ := hb
      have hxb' : x ∈ phi pres T j a := hxb
      rw [mem_phi] at hxb'
      rcases hxb' with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Or.inl ⟨v, Finset.mem_biUnion.mpr ⟨a, haA, hv⟩, rfl⟩
      · exact Or.inr ⟨v, Finset.mem_biUnion.mpr ⟨a, haA, hv⟩, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · rw [Finset.mem_biUnion] at hv
        obtain ⟨a, haA, hva⟩ := hv
        exact ⟨phi pres T j a, Finset.mem_image_of_mem _ haA,
          (mem_phi pres T j a _).mpr (Or.inl ⟨v, hva, rfl⟩)⟩
      · rw [Finset.mem_biUnion] at hv
        obtain ⟨a, haA, hva⟩ := hv
        exact ⟨phi pres T j a, Finset.mem_image_of_mem _ haA,
          (mem_phi pres T j a _).mpr (Or.inr ⟨v, hva, rfl⟩)⟩
  rw [hunion]
  constructor
  · intro h
    exact phi_mem pres T π hT hA0 j hj _ h
  · intro h
    have h' := (mem_cpfP_iff pres _).mp h j
    rwa [fibAt_phi_self pres T π hA0 j hj _ hsv] at h'

/-- The swapped orbit part is the orbit complex of `(CPF(P_j), q)` (through the orbit iso criterion). -/
theorem simpIso_orbitC_orbPart (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (j : Fin pres.r) (hj : π j ≠ j) :
    SimpIso (orbitC (cpf (pres.Q j).cs (pres.Q j).chi) (act (pres.Q j).cs (g2 j)))
      (orbPart pres T π j) := by
  have key := JoinApi.simpIso_orbitC_of_atoms (cpf (pres.Q j).cs (pres.Q j).chi)
    (act (pres.Q j).cs (g2 j)) (cpfP pres) T (cpf_isComplex _ _) (isComplex_cpfP pres)
    (fun a' => fibIdx a' ⊆ {j, π j}) (phi pres T j) (phi_injOn pres T π g2 hA0 j hj)
    (fun a ha => phi_mem_atoms pres T π g2 hT hA0 hA2 j hj a ha)
    (fun a' ha' hP => exists_phi_eq pres T π g2 hT hA0 hA2 j hj a' ha' hP)
    (fun A hA => face_iff pres T π g2 hT hA0 j hj A hA)
  have e1 : orbPart pres T π j =
      (orbitC (cpfP pres) T).filter fun A => ∀ a ∈ A, fibIdx a.val ⊆ {j, π j} :=
    Finset.filter_congr fun _ _ => Iff.rfl
  rw [e1]
  exact key

end Swap

section Exports

theorem orbPart_swapped {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (j : Fin pres.r) (hj : π j ≠ j) :
    SimpIso (orbPart pres T π j) (piece (pres.Q j) none (g2 j) 1) ∧ InPStar (orbPart pres T π j) := by
  have h0 : piece (pres.Q j) none (g2 j) 1 =
      orbitC (cpf (pres.Q j).cs (pres.Q j).chi) (act (pres.Q j).cs (g2 j)) := by
    simp only [piece, pieceT_none_one]
  have h1 : SimpIso (orbPart pres T π j) (piece (pres.Q j) none (g2 j) 1) := by
    rw [h0]
    exact F16.Glue.simpIso_symm _ _ (simpIso_orbitC_orbPart pres T π g2 hT hA0 hA2 j hj)
  exact ⟨h1, Or.inr ⟨pres.Q j, none, g2 j, 1, ⟨fun _ _ => rfl, fun _ => rfl⟩, mul_one 1, h1⟩⟩

end Exports

end PieceSwap

end F18
