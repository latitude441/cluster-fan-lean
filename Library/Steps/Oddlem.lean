/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussfan
public import Library.StepsL3s.Shend
public import Library.Base031.PureGlue
public import Library.Base016.IsoCM
public import Library.Base018.JoinApi
public import Library.Base016.OrbitApi
public import Library.Steps.S9fan
public import Library.Steps.Fusslift
public import Library.Steps.Carter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ODDLEM

open F1 F16 F16.OrbitApi

attribute [local instance high] Finset.decidableDforallFinset

section Small
variable {P : Type} [LinearOrder P]

theorem dim_le_of {K : Finset (Finset P)} {n : ℕ} (h : ∀ S ∈ K, S.card ≤ n) : dim K ≤ (n : ℤ) - 1 := by
  unfold dim
  have : K.sup Finset.card ≤ n := Finset.sup_le h
  omega

theorem dim_eq_of {K : Finset (Finset P)} {n : ℕ} (h : ∀ S ∈ K, S.card ≤ n) {S : Finset P} (hS : S ∈ K) (hn : S.card = n) : dim K = (n : ℤ) - 1 := by
  have h1 := dim_le_of h
  have h2 : S.card ≤ K.sup Finset.card := Finset.le_sup (f := Finset.card) hS
  unfold dim at h1 ⊢
  omega

/-- a complex with at most one vertex in each face is Cohen-Macaulay -/
theorem cm_small {K : Finset (Finset P)} (hK : IsComplex K) (h : ∀ S ∈ K, S.card ≤ 1) : IsCM K := by
  have h1 := dim_le_of h
  exact F16.IsoCM.isCM_of_dim_le_zero K hK (by simpa using h1)

/-- the 4-cycle is Cohen-Macaulay -/
theorem cm_four {K : Finset (Finset P)} {a b a' b' : P} (h1 : a ≠ b) (h2 : a ≠ b') (h3 : a' ≠ b) (h4 : a' ≠ b') (h5 : a ≠ a') (h6 : b ≠ b')
    (hK : IsComplex K) (k1 : ({a, b} : Finset P) ∈ K) (k2 : ({a, b'} : Finset P) ∈ K) (k3 : ({a', b'} : Finset P) ∈ K) (k4 : ({a', b} : Finset P) ∈ K)
    (h : ∀ S ∈ K, S ⊆ {a, b} ∨ S ⊆ {a, b'} ∨ S ⊆ {a', b'} ∨ S ⊆ {a', b}) : IsCM K := by
  have c1 : ({a, b} : Finset P).card = 2 := Finset.card_pair h1
  have c2 : ({a, b'} : Finset P).card = 2 := Finset.card_pair h2
  have c3 : ({a', b'} : Finset P).card = 2 := Finset.card_pair h4
  have c4 : ({a', b} : Finset P).card = 2 := Finset.card_pair h3
  have hle : ∀ S ∈ K, S.card ≤ 2 := by
    intro S hS
    rcases h S hS with h | h | h | h
    · exact (Finset.card_le_card h).trans c1.le
    · exact (Finset.card_le_card h).trans c2.le
    · exact (Finset.card_le_card h).trans c3.le
    · exact (Finset.card_le_card h).trans c4.le
  have hd := dim_eq_of hle k1 c1
  let Fc : ℕ → Finset P := fun i => match i with
    | 0 => {a, b}
    | 1 => {a, b'}
    | 2 => {a', b'}
    | _ => {a', b}
  have f0 : Fc 0 = {a, b} := rfl
  have f1 : Fc 1 = {a, b'} := rfl
  have f2 : Fc 2 = {a', b'} := rfl
  have f3 : Fc 3 = {a', b} := rfl
  refine (SHCM.unitProof_SHCM.{0, 0}).2.1 P K ⟨4, Fc, by norm_num, fun S => ⟨fun hS => ?_, ?_⟩, ?_, ?_⟩
  · rcases h S hS with h | h | h | h
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
    · exact ⟨3, by norm_num, h⟩
  · rintro ⟨i, hi, hS⟩
    have : Fc i ∈ K := by interval_cases i <;> assumption
    exact hK.2 _ this _ hS
  · intro i hi
    rw [hd]
    have : (Fc i).card = 2 := by interval_cases i <;> assumption
    rw [this]; norm_num
  · have e : ∀ x y : P, x ∈ ({x, y} : Finset P) := fun x y => by simp
    have e' : ∀ x y : P, y ∈ ({x, y} : Finset P) := fun x y => by simp
    have ne1 : ∀ {S T : Finset P} {x : P}, x ∈ S → x ∉ T → S ≠ T := fun hx hx' he => hx' (he ▸ hx)
    intro i j hij hj
    interval_cases j
    · omega
    · obtain rfl : i = 0 := by omega
      rw [f0, f1]
      refine ⟨ne1 (e' a b) (by simp [h1.symm, h6]), 0, by norm_num, by rw [f0]; exact Finset.inter_subset_left, b', e' a b', ?_⟩
      rw [f0]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl, h | h⟩
        · exact ⟨h2, Or.inl rfl⟩
        · exact ⟨h2, Or.inl rfl⟩
        · exact absurd h h1.symm
        · exact absurd h h6
      · rintro ⟨h, h' | h'⟩
        · exact ⟨Or.inl h', Or.inl h'⟩
        · exact absurd h' h
    · have key : Fc 1 ∩ Fc 2 = (Fc 2).erase a' := by
        rw [f1, f2]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · exact absurd h h5
          · exact absurd h h2
          · exact absurd h.symm h4
          · exact ⟨h4.symm, Or.inr rfl⟩
        · rintro ⟨h, h' | h'⟩
          · exact absurd h' h
          · exact ⟨Or.inr h', Or.inr h'⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · refine ⟨by rw [f0, f2]; exact ne1 (e a b) (by simp [h5, h2]), 1, by norm_num, ?_, a', e a' b', key⟩
        rw [f0, f1, f2]; intro x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨h, h' | h'⟩
        · exfalso; rcases h with h | h
          · exact h5 (h.symm.trans h')
          · exact h3 (h'.symm.trans h)
        · exact Or.inr h'
      · exact ⟨by rw [f1, f2]; exact ne1 (e a b') (by simp [h5, h2]), 1, by norm_num, Finset.inter_subset_left, a', e a' b', key⟩
    · have key : Fc 0 ∩ Fc 3 = (Fc 3).erase a' := by
        rw [f0, f3]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · exact absurd h h5
          · exact absurd h h1
          · exact absurd h.symm h3
          · exact ⟨h3.symm, Or.inr rfl⟩
        · rintro ⟨h, h' | h'⟩
          · exact absurd h' h
          · exact ⟨Or.inr h', Or.inr h'⟩
      have key' : Fc 2 ∩ Fc 3 = (Fc 3).erase b := by
        rw [f2, f3]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · exact ⟨h3, Or.inl rfl⟩
          · exact absurd h h3
          · exact absurd h.symm h4
          · exact absurd h.symm h6
        · rintro ⟨h, h' | h'⟩
          · exact ⟨Or.inl h', Or.inl h'⟩
          · exact absurd h' h
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact ⟨by rw [f0, f3]; exact ne1 (e a b) (by simp [h5, h1]), 0, by norm_num, Finset.inter_subset_left, a', e a' b, key⟩
      · refine ⟨by rw [f1, f3]; exact ne1 (e a b') (by simp [h5, h1]), 0, by norm_num, ?_, a', e a' b, key⟩
        rw [f1, f3, f0]; intro x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨h, h' | h'⟩
        · exfalso; rcases h with h | h
          · exact h5 (h.symm.trans h')
          · exact h4 (h'.symm.trans h)
        · exact Or.inr h'
      · exact ⟨by rw [f2, f3]; exact ne1 (e' a' b') (by simp [h4.symm, h6.symm]), 2, by norm_num, Finset.inter_subset_left, b, e' a' b, key'⟩

end Small

section Orb
variable {V : Type} [LinearOrder V] {Y Y' : Finset (Finset V)} {T T' : V → V}
attribute [local instance] F16.AtomOf.linearOrder

theorem fix_atom {v : V} (hv : ({v} : Finset V) ∈ Y) (hT : T v = v) : ({v} : Finset V) ∈ atoms Y T := by
  refine mem_atoms_iff.2 ⟨hv, Finset.singleton_nonempty v, by simp [hT], fun t _ ht hn _ => ?_⟩
  rcases Finset.subset_singleton_iff.1 ht with h | h
  · exact absurd h hn.ne_empty
  · exact h

theorem atom_mem {A : AtomOf V} : A ∈ (atoms Y T).map (AtomOf.emb V) ↔ A.val ∈ atoms Y T := by
  constructor
  · intro h; obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 h; exact hs
  · intro h; exact Finset.mem_map.2 ⟨A.val, h, by cases A; rfl⟩

theorem atom_ext {A B : AtomOf V} (h : A.val = B.val) : A = B := by cases A; cases B; exact congrArg AtomOf.mk h

theorem val_mk (s : Finset V) : (AtomOf.mk s).val = s := rfl

/-- the union of a face of the orbit complex is a stable face -/
theorem union_stable {S : Finset (AtomOf V)} (hS : S ∈ orbitC Y T) : S.biUnion AtomOf.val ∈ Y ∧ (S.biUnion AtomOf.val).image T = S.biUnion AtomOf.val := by
  obtain ⟨h1, h2⟩ := mem_orbitC_iff.1 hS
  refine ⟨h2, ?_⟩
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun A hA => (mem_atoms_iff.1 (atom_mem.1 (h1 hA))).2.2.1

/-- two atoms give two points -/
theorem two_atoms (hY : IsComplex Y) {S : Finset (AtomOf V)} (hS : S ∈ orbitC Y T) (hc : ¬ S.card ≤ 1) (hU : (S.biUnion AtomOf.val).card ≤ 2) :
    ∃ a b : V, a ≠ b ∧ ({a, b} : Finset V) ∈ Y ∧ T a = a ∧ T b = b := by
  obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  obtain ⟨h1, h2⟩ := mem_orbitC_iff.1 hS
  have hA' := atom_mem.1 (h1 hA)
  have hB' := atom_mem.1 (h1 hB)
  obtain ⟨a, ha⟩ := (mem_atoms_iff.1 hA').2.1
  obtain ⟨b, hb⟩ := (mem_atoms_iff.1 hB').2.1
  have hd : ∀ v, v ∈ A.val → v ∈ B.val → False := fun v h h' => hne (atom_ext (atom_eq_of_mem hY hA' hB' h h'))
  have hab : a ≠ b := fun h => hd a ha (h ▸ hb)
  have aU : a ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, ha⟩
  have bU : b ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨B, hB, hb⟩
  have hsub : ({a, b} : Finset V) ⊆ S.biUnion AtomOf.val := by
    intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
    · exact aU
    · rw [Finset.mem_singleton.1 hx]; exact bU
  have heq : ({a, b} : Finset V) = S.biUnion AtomOf.val := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hU)
  have cover : ∀ v ∈ S.biUnion AtomOf.val, v = a ∨ v = b := fun v hv => by rw [← heq] at hv; simpa using hv
  refine ⟨a, b, hab, heq ▸ h2, ?_, ?_⟩
  · have h3 := mem_of_image_eq (mem_atoms_iff.1 hA').2.2.1 ha
    rcases cover _ (Finset.mem_biUnion.2 ⟨A, hA, h3⟩) with h | h
    · exact h
    · exact (hd b (h ▸ h3) hb).elim
  · have h3 := mem_of_image_eq (mem_atoms_iff.1 hB').2.2.1 hb
    rcases cover _ (Finset.mem_biUnion.2 ⟨B, hB, h3⟩) with h | h
    · exact (hd a ha (h ▸ h3)).elim
    · exact h

/-- an edge of two fixed points is a face of the orbit complex -/
theorem edge_face (hY : IsComplex Y) {a b : V} (hab : ({a, b} : Finset V) ∈ Y) (ha : T a = a) (hb : T b = b) :
    ({⟨{a}⟩, ⟨{b}⟩} : Finset (AtomOf V)) ∈ orbitC Y T := by
  refine mem_orbitC_iff.2 ⟨fun A hA => atom_mem.2 ?_, ?_⟩
  · rcases Finset.mem_insert.1 hA with rfl | hA
    · exact fix_atom (hY.2 _ hab _ (by simp)) ha
    · rw [Finset.mem_singleton.1 hA]; exact fix_atom (hY.2 _ hab _ (by simp)) hb
  · rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    exact hab

theorem no_two (hY : IsComplex Y) (h : ¬ ∃ a b : V, a ≠ b ∧ ({a, b} : Finset V) ∈ Y ∧ T a = a ∧ T b = b)
    (hU : ∀ c ∈ Y, c.image T = c → c.card ≤ 2) : IsCM (orbitC Y T) := by
  refine cm_small (OrbitApi.orbitC_isComplex Y T hY) fun S hS => ?_
  by_contra hc
  have h1 := union_stable hS
  exact h (two_atoms hY hS hc (hU _ h1.1 h1.2))

/-- four fixed points in a cycle that hold all stable faces -/
theorem cm_orbit_four (hY : IsComplex Y) {a b a' b' : V} (h1 : a ≠ b) (h2 : a ≠ b') (h3 : a' ≠ b) (h4 : a' ≠ b') (h5 : a ≠ a') (h6 : b ≠ b')
    (fa : T a = a) (fb : T b = b) (fa' : T a' = a') (fb' : T b' = b')
    (k1 : ({a, b} : Finset V) ∈ Y) (k2 : ({a, b'} : Finset V) ∈ Y) (k3 : ({a', b'} : Finset V) ∈ Y) (k4 : ({a', b} : Finset V) ∈ Y)
    (h : ∀ c ∈ Y, c.image T = c → c ⊆ {a, b} ∨ c ⊆ {a, b'} ∨ c ⊆ {a', b'} ∨ c ⊆ {a', b}) : IsCM (orbitC Y T) := by
  have ne : ∀ {x y : V}, x ≠ y → (⟨{x}⟩ : AtomOf V) ≠ ⟨{y}⟩ := fun hxy he => hxy (Finset.singleton_injective (congrArg AtomOf.val he))
  have key : ∀ {x y : V} {S : Finset (AtomOf V)}, S ∈ orbitC Y T → T x = x → T y = y → ({x, y} : Finset V) ∈ Y → S.biUnion AtomOf.val ⊆ {x, y} →
      S ⊆ {⟨{x}⟩, ⟨{y}⟩} := by
    intro x y S hS hx hy hxy hs A hA
    have hA' := atom_mem.1 ((mem_orbitC_iff.1 hS).1 hA)
    obtain ⟨v, hv⟩ := (mem_atoms_iff.1 hA').2.1
    rcases Finset.mem_insert.1 (hs (Finset.mem_biUnion.2 ⟨A, hA, hv⟩)) with rfl | hv'
    · exact Finset.mem_insert.2 (Or.inl (atom_ext (atom_eq_of_mem hY hA' (fix_atom (hY.2 _ hxy _ (by simp)) hx) hv (Finset.mem_singleton_self _))))
    · rw [Finset.mem_singleton] at hv'; subst hv'
      exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (atom_ext (atom_eq_of_mem hY hA' (fix_atom (hY.2 _ hxy _ (by simp)) hy) hv (Finset.mem_singleton_self _)))))
  refine cm_four (ne h1) (ne h2) (ne h3) (ne h4) (ne h5) (ne h6) (OrbitApi.orbitC_isComplex Y T hY) (edge_face hY k1 fa fb) (edge_face hY k2 fa fb')
    (edge_face hY k3 fa' fb') (edge_face hY k4 fa' fb) fun S hS => ?_
  have hs := union_stable hS
  rcases h _ hs.1 hs.2 with h | h | h | h
  · exact Or.inl (key hS fa fb k1 h)
  · exact Or.inr (Or.inl (key hS fa fb' k2 h))
  · exact Or.inr (Or.inr (Or.inl (key hS fa' fb' k3 h)))
  · exact Or.inr (Or.inr (Or.inr (key hS fa' fb k4 h)))

theorem orbit_iso (hY : IsComplex Y) (hY' : IsComplex Y') (ψ : V → V)
    (hinj : ∀ c ∈ Y, c.image T = c → ∀ c' ∈ Y, c'.image T = c' → ∀ v ∈ c, ∀ v' ∈ c', ψ v = ψ v' → v = v')
    (h1 : ∀ c ∈ Y, c.image T = c → c.image ψ ∈ Y' ∧ (c.image ψ).image T' = c.image ψ)
    (h2 : ∀ c' ∈ Y', c'.image T' = c' → ∃ c ∈ Y, c.image T = c ∧ c.image ψ = c') :
    SimpIso (orbitC Y T) (orbitC Y' T') := by
  classical
  have sub : ∀ {c d : Finset V}, c ∈ Y → c.image T = c → d ∈ Y → d.image T = d → c.image ψ ⊆ d.image ψ → c ⊆ d := by
    intro c d hc hcT hd hdT h v hv
    obtain ⟨w, hw, he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem ψ hv))
    rw [← hinj d hd hdT c hc hcT w hw v hv he]; exact hw
  have at1 : ∀ {s : Finset V}, s ∈ atoms Y T → s.image ψ ∈ atoms Y' T' := by
    intro s hs
    obtain ⟨a1, a2, a3, a4⟩ := mem_atoms_iff.1 hs
    obtain ⟨b1, b2⟩ := h1 s a1 a3
    refine mem_atoms_iff.2 ⟨b1, a2.image ψ, b2, fun t ht hts hn hT => ?_⟩
    obtain ⟨c, hc, hcT, rfl⟩ := h2 t ht hT
    rw [a4 c hc (sub hc hcT a1 a3 hts) (by simpa using hn) hcT]
  have at2 : ∀ {s : Finset V}, s ∈ atoms Y' T' → ∃ t ∈ atoms Y T, t.image ψ = s := by
    intro s hs
    obtain ⟨a1, a2, a3, a4⟩ := mem_atoms_iff.1 hs
    obtain ⟨c, hc, hcT, rfl⟩ := h2 s a1 a3
    refine ⟨c, mem_atoms_iff.2 ⟨hc, by simpa using a2, hcT, fun t ht hts hn hT => ?_⟩, rfl⟩
    obtain ⟨b1, b2⟩ := h1 t ht hT
    have h3 := a4 _ b1 (Finset.image_subset_image hts) (hn.image ψ) b2
    exact Finset.Subset.antisymm hts (sub hc hcT ht hT h3.ge)
  have vK : ∀ {K : Finset (Finset (AtomOf V))}, IsComplex K → ∀ s ∈ K, s ⊆ verts K := fun hK s hs => F18.JoinApi.face_subset_verts_aux _ hK s hs
  have cK := OrbitApi.orbitC_isComplex Y T hY
  have cK' := OrbitApi.orbitC_isComplex Y' T' hY'
  have mv : ∀ A : AtomOf V, A ∈ verts (orbitC Y T) ↔ A.val ∈ atoms Y T := by
    intro A
    rw [F18.JoinApi.mem_verts_iff, mem_orbitC_iff, Finset.singleton_subset_iff, atom_mem, Finset.singleton_biUnion]
    exact ⟨fun h => h.1, fun h => ⟨h, (mem_atoms_iff.1 h).1⟩⟩
  have mv' : ∀ A : AtomOf V, A ∈ verts (orbitC Y' T') ↔ A.val ∈ atoms Y' T' := by
    intro A
    rw [F18.JoinApi.mem_verts_iff, mem_orbitC_iff, Finset.singleton_subset_iff, atom_mem, Finset.singleton_biUnion]
    exact ⟨fun h => h.1, fun h => ⟨h, (mem_atoms_iff.1 h).1⟩⟩
  let f : AtomOf V → AtomOf V := fun A => ⟨A.val.image ψ⟩
  refine F18.JoinApi.simpIso_of_bijOn _ _ (vK cK) (vK cK') f (fun A hA => (mv' _).2 (at1 ((mv A).1 hA))) (fun A hA B hB he => ?_) (fun B hB => ?_) fun s hs => ?_
  · have hA' := mem_atoms_iff.1 ((mv A).1 hA)
    have hB' := mem_atoms_iff.1 ((mv B).1 hB)
    have he' : A.val.image ψ = B.val.image ψ := congrArg AtomOf.val he
    exact atom_ext (Finset.Subset.antisymm (sub hA'.1 hA'.2.2.1 hB'.1 hB'.2.2.1 he'.le) (sub hB'.1 hB'.2.2.1 hA'.1 hA'.2.2.1 he'.ge))
  · obtain ⟨t, ht, he⟩ := at2 ((mv' B).1 hB)
    exact ⟨⟨t⟩, (mv _).2 ht, atom_ext he⟩
  · have hsa : ∀ A ∈ s, A.val ∈ atoms Y T := fun A hA => (mv A).1 (hs hA)
    have hst : (s.biUnion AtomOf.val).image T = s.biUnion AtomOf.val := by
      rw [Finset.biUnion_image]
      exact Finset.biUnion_congr rfl fun A hA => (mem_atoms_iff.1 (hsa A hA)).2.2.1
    have hb : (s.image f).biUnion AtomOf.val = (s.biUnion AtomOf.val).image ψ := by
      rw [Finset.image_biUnion, Finset.biUnion_image]
    rw [mem_orbitC_iff, mem_orbitC_iff, hb]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨fun B hB => ?_, (h1 _ h hst).1⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      exact atom_mem.2 (at1 (hsa A hA))
    · rintro ⟨-, h⟩
      refine ⟨fun A hA => atom_mem.2 (hsa A hA), ?_⟩
      have h3 : ((s.biUnion AtomOf.val).image ψ).image T' = (s.biUnion AtomOf.val).image ψ := by
        rw [Finset.biUnion_image, Finset.biUnion_image]
        exact Finset.biUnion_congr rfl fun A hA => (h1 _ (mem_atoms_iff.1 (hsa A hA)).1 (mem_atoms_iff.1 (hsa A hA)).2.2.1).2
      obtain ⟨c, hc, hcT, he⟩ := h2 _ h h3
      have : s.biUnion AtomOf.val = c := by
        refine Finset.Subset.antisymm (fun v hv => ?_) (fun v hv => ?_)
        · obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hv
          have hv' : ψ v ∈ c.image ψ := by rw [he]; exact Finset.mem_image_of_mem ψ hv
          obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv'
          have h4 := mem_atoms_iff.1 (hsa A hA)
          rw [← hinj c hc hcT _ h4.1 h4.2.2.1 w hw v hvA hwv]; exact hw
        · have hv' : ψ v ∈ (s.biUnion AtomOf.val).image ψ := by rw [← he]; exact Finset.mem_image_of_mem ψ hv
          obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv'
          obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hw
          have h4 := mem_atoms_iff.1 (hsa A hA)
          rw [← hinj _ h4.1 h4.2.2.1 c hc hcT w hvA v hv hwv]; exact hw
      rw [this]; exact hc

theorem cm_iff_of_iso {P P' : Type} [LinearOrder P] [LinearOrder P'] {X : Finset (Finset P)} {X' : Finset (Finset P')} (h : SimpIso X X') : IsCM X ↔ IsCM X' :=
  F16.Glue.simpIso_isCM X X' h

end Orb

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the two reflections: `false` is `S`, `true` is `T` -/
noncomputable def Gt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Bool → FUSS.FussVtx B → FUSS.FussVtx B
  | false => R3EVEN.fuS χ m
  | true => R3EVEN.fuT χ m

/-- the points of `Y` fixed by `w^2` -/
noncomputable def Y2 (cs : CoxeterSystem M W) (A : Set (B →₀ ℝ)) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  R3EVEN.flat M A ⊓ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w * F16.CoxeterSystem.geometricRepresentation cs w - 1)

theorem mem_Y2 {cs : CoxeterSystem M W} {A : Set (B →₀ ℝ)} {w : W} {y : B →₀ ℝ} : y ∈ Y2 cs A w ↔
    y ∈ R3EVEN.flat M A ∧ F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w y) = y := by
  unfold Y2; simp [sub_eq_zero]

theorem act_S [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (w : W) (v : FUSS.FussVtx B) :
    R3EVEN.fuS χ m (R3EVEN.fuAct cs w v) = R3EVEN.fuAct cs w (R3EVEN.fuS χ m v) := by
  unfold R3EVEN.fuS R3EVEN.fuAct
  dsimp only
  split_ifs <;> simp

theorem act_R [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (w : W) (v : FUSS.FussVtx B) :
    R3EVEN.fuR χ m (R3EVEN.fuAct cs w v) = R3EVEN.fuAct cs w (R3EVEN.fuR χ m v) := by
  unfold R3EVEN.fuR R3EVEN.fuAct
  dsimp only
  split_ifs <;> simp

theorem act_G [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (t : Bool) (w : W) (v : FUSS.FussVtx B) :
    Gt χ m t (R3EVEN.fuAct cs w v) = R3EVEN.fuAct cs w (Gt χ m t v) := by
  cases t
  · exact act_S χ m w v
  · change R3EVEN.fuS χ m (R3EVEN.fuR χ m _) = R3EVEN.fuAct cs w (R3EVEN.fuS χ m (R3EVEN.fuR χ m v))
    rw [act_R, act_S]

theorem pt_S [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FUSS.FussVtx B) : (R3EVEN.fuS χ m v).pt = v.pt ∨ (R3EVEN.fuS χ m v).pt = -v.pt := by
  unfold R3EVEN.fuS
  split_ifs <;> simp

theorem pt_R [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FUSS.FussVtx B) : (R3EVEN.fuR χ m v).pt = v.pt ∨ (R3EVEN.fuR χ m v).pt = -v.pt := by
  unfold R3EVEN.fuR
  split_ifs <;> simp

theorem pt_G [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (t : Bool) (v : FUSS.FussVtx B) : (Gt χ m t v).pt = v.pt ∨ (Gt χ m t v).pt = -v.pt := by
  cases t
  · exact pt_S χ m v
  · change (R3EVEN.fuS χ m (R3EVEN.fuR χ m v)).pt = _ ∨ (R3EVEN.fuS χ m (R3EVEN.fuR χ m v)).pt = _
    rcases pt_S χ m (R3EVEN.fuR χ m v) with h | h <;> rcases pt_R χ m v with h' | h' <;> rw [h, h'] <;> simp

theorem pt_Rit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m j : ℕ) (v : FUSS.FussVtx B) :
    ((R3EVEN.fuR χ m)^[j] v).pt = v.pt ∨ ((R3EVEN.fuR χ m)^[j] v).pt = -v.pt := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases pt_R χ m ((R3EVEN.fuR χ m)^[j] v) with h | h <;> rcases ih with h' | h' <;> rw [h, h'] <;> simp

theorem act_mul [Fintype B] (cs : CoxeterSystem M W) (a b : W) (v : FUSS.FussVtx B) : R3EVEN.fuAct cs a (R3EVEN.fuAct cs b v) = R3EVEN.fuAct cs (a * b) v := by
  unfold R3EVEN.fuAct
  dsimp only
  rw [map_mul]; rfl

end Defs

section Stable
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "gg" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "stp" => fun (n : ℤ) => rotL Q.B (Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))

include hχ hm in
theorem G_vert (t : Bool) {v : Vx} (hv : v ∈ verts XX) : Gt χ m t v ∈ verts XX := by
  cases t
  · exact S_vert Q hχ hm hv
  · exact S_vert Q hχ hm (R_vert Q hχ hm hv)

include hχ hm in
theorem G_inv (t : Bool) {v : Vx} (hv : v ∈ verts XX) : Gt χ m t (Gt χ m t v) = v := by
  have h := group_rel Q hχ hm hv
  cases t
  · exact h.2.2.1
  · exact h.2.2.2

include hχ hm in
/-- `(G w)^2 = w^2` on vertices -/
theorem sq_eq (t : Bool) (w : Q.G) {v : Vx} (hv : v ∈ verts XX) :
    Gt χ m t (R3EVEN.fuAct Q.cs w (Gt χ m t (R3EVEN.fuAct Q.cs w v))) = R3EVEN.fuAct Q.cs (w * w) v := by
  rw [act_G, act_G, act_G, G_inv Q hχ hm t hv, act_mul]

include hχ hm in
/-- each vertex of a stable face returns after two steps and its point is fixed by `w^2` -/
theorem stable_sq (t : Bool) (w : Q.G) {c : Finset Vx} (hc : c ∈ XX) (hT : c.image (fun v => Gt χ m t (R3EVEN.fuAct Q.cs w v)) = c) {v : Vx} (hv : v ∈ c) :
    gg w (gg w v.pt) = v.pt := by
  have h1 := OrbitApi.mem_of_image_eq hT (OrbitApi.mem_of_image_eq hT hv)
  rw [sq_eq Q hχ hm t w (face_vert Q hχ hm hc hv)] at h1
  have h2 := lab_inj Q hχ hm hc h1 hv rfl rfl
  have h3 := congrArg FUSS.FussVtx.pt h2
  change gg (w * w) v.pt = v.pt at h3
  rw [map_mul] at h3
  exact h3

open Classical in
theorem mem_Yf {A : Set (Q.B →₀ ℝ)} {c : Finset Vx} : c ∈ R3EVEN.cpfmY Q.cs χ m A ↔ c ∈ XX ∧ ∀ v ∈ c, v.pt ∈ R3EVEN.flat Q.M A := by
  unfold R3EVEN.cpfmY; rw [Finset.mem_filter]

include hχ hm in
theorem Yf_cx (A : Set (Q.B →₀ ℝ)) : IsComplex (R3EVEN.cpfmY Q.cs χ m A) := by
  have h := cpf_cx Q hχ hm
  refine ⟨(mem_Yf Q).2 ⟨h.1, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_Yf Q).1 hs
  exact (mem_Yf Q).2 ⟨h.2 s h1 t hts, fun v hv => h2 v (hts hv)⟩

include hχ hm in
/-- a stable face over `Y` has at most `dim Y_2` vertices -/
theorem stable_card (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ)) {c : Finset Vx} (hc : c ∈ R3EVEN.cpfmY Q.cs χ m A)
    (hT : c.image (fun v => Gt χ m t (R3EVEN.fuAct Q.cs w v)) = c) : c.card ≤ Module.finrank ℝ (Y2 Q.cs A w) := by
  obtain ⟨h1, h2⟩ := (mem_Yf Q).1 hc
  let f : c → Y2 Q.cs A w := fun v => ⟨v.1.pt, mem_Y2.2 ⟨h2 _ v.2, stable_sq Q hχ hm t w h1 hT v.2⟩⟩
  have hf : LinearIndependent ℝ f := LinearIndependent.of_comp (Submodule.subtype _) (pts_ind Q hχ hm h1)
  have h := hf.fintype_card_le_finrank
  rwa [Fintype.card_coe] at h

include hχ hm in
/-- two vertices of one face with points equal up to sign are equal -/
theorem pt_sep {c : Finset Vx} (hc : c ∈ XX) {u v : Vx} (hu : u ∈ c) (hv : v ∈ c) (h : u.pt = v.pt ∨ u.pt = -v.pt) : u = v := by
  by_contra hne
  have hi := pts_ind Q hχ hm hc
  have h2 := (linearIndependent_iff'.1 hi) {⟨u, hu⟩, ⟨v, hv⟩} (fun x => if x.1 = u then 1 else if u.pt = v.pt then -1 else 1) (by
    rw [Finset.sum_pair (by simpa using hne)]
    dsimp only
    rw [if_pos rfl, if_neg (fun h => hne h.symm)]
    split_ifs with h'
    · rw [h']; simp
    · rw [h.resolve_left h']; simp) ⟨u, hu⟩ (by simp)
  simp at h2

/-- the shift that makes the reflection a complex conjugation -/
def off (m : ℕ) (t : Bool) : ℤ := if t then (m : ℤ) - 1 else m

variable (χ m) in
/-- the ray turned so that `S` (respectively `T`) is a complex conjugation -/
noncomputable def rr (t : Bool) (v : Vx) : (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := stp (off m t) (ray χ m false v)

include hχ hm in
theorem rr_G (t : Bool) {v : Vx} (hv : v ∈ verts XX) : rr Q χ m t (Gt χ m t v) = cj (rr Q χ m t v) := by
  have b0 : bt false = 0 := rfl
  cases t
  · change stp _ (ray χ m false (R3EVEN.fuS χ m v)) = cj (stp _ (ray χ m false v))
    rw [ray_S Q hχ hm false hv, cj_stp, stp_add]
    congr 4
    rw [b0, show off m false = (m : ℤ) from rfl]; push_cast; ring
  · change stp _ (ray χ m false (R3EVEN.fuS χ m (R3EVEN.fuR χ m v))) = cj (stp _ (ray χ m false v))
    rw [ray_S Q hχ hm false (R_vert Q hχ hm hv), ray_R Q hχ hm false hv, cj_stp, cj_stp, stp_add, stp_add]
    congr 4
    rw [b0, show off m true = (m : ℤ) - 1 from rfl]; push_cast; ring

include hχ in
theorem rr_W (t : Bool) (w : Q.G) (v : Vx) : rr Q χ m t (R3EVEN.fuAct Q.cs w v) = wL Q.cs w (rr Q χ m t v) := by
  unfold rr
  dsimp only
  rw [ray_W Q hχ, wL_rotL]

include hχ hm in
theorem rr_inj (t : Bool) {v v' : Vx} (hv : v ∈ verts XX) (hv' : v' ∈ verts XX) (h : rr Q χ m t v = rr Q χ m t v') : v = v' := by
  refine ray_inj' Q hχ hm hv hv' (b := false) ?_
  have h1 := congrArg (stp (-off m t)) h
  unfold rr at h1
  rw [stp_add, stp_add, neg_add_cancel, stp_zero, stp_zero] at h1
  exact h1

include hχ in
/-- the form of the ray -/
theorem rr_form (t : Bool) (v : Vx) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ rr Q χ m t v = (c • v.pt, s • v.pt) ∧ (c = 0 → Even (m * hh Q + 2)) := by
  unfold rr
  dsimp only
  rw [ray_eq Q hχ, rotL_phv]
  refine ⟨_, _, Real.cos_sq_add_sin_sq _, rfl, fun h => ?_⟩
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have hp := Real.pi_ne_zero
  have hL : (((m * hh Q : ℕ) : ℝ) + 2) ≠ 0 := by positivity
  have h2 : 2 * (((phase χ m v + bt false + off m t : ℤ)) : ℝ) = (2 * (k : ℝ) + 1) * (((m * hh Q : ℕ) : ℝ) + 2) := by
    field_simp at hk
    linarith
  have h3 : 2 * (phase χ m v + bt false + off m t) = (2 * k + 1) * (((m * hh Q : ℕ) : ℤ) + 2) := by exact_mod_cast h2
  have h4 : Even ((2 * k + 1) * (((m * hh Q : ℕ) : ℤ) + 2)) := h3 ▸ even_two_mul _
  rcases Int.even_mul.1 h4 with h5 | h5
  · exact absurd h5 (Int.not_even_two_mul_add_one k)
  · have h6 : Even (((m * hh Q + 2 : ℕ)) : ℤ) := by push_cast at h5 ⊢; exact h5
    exact (Int.even_coe_nat _).1 h6

include hχ hm in
/-- at even `L` the half turn is a power of `R` -/
theorem rr_neg (t : Bool) (hL : Even (m * hh Q + 2)) {v : Vx} (hv : v ∈ verts XX) :
    (R3EVEN.fuR χ m)^[(m * hh Q + 2) / 2] v ∈ verts XX ∧ rr Q χ m t ((R3EVEN.fuR χ m)^[(m * hh Q + 2) / 2] v) = -rr Q χ m t v := by
  have h := Rit Q hχ hm ((m * hh Q + 2) / 2) hv
  refine ⟨h.1, ?_⟩
  obtain ⟨k, hk⟩ := hL
  have hk2 : (m * hh Q + 2) / 2 = k := by omega
  have hkR : ((m * hh Q : ℕ) : ℝ) + 2 = 2 * (k : ℝ) := by
    have : ((m * hh Q + 2 : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by rw [hk]
    push_cast at this ⊢; linarith
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h0; rw [h0] at hkR
    have : (0 : ℝ) ≤ ((m * hh Q : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  unfold rr
  rw [h.2 false, stp_add, add_comm (off m t), ← stp_add, hk2]
  have hpi : ∀ z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ), stp (-2 * (k : ℕ)) z = -z := by
    intro z
    dsimp only
    have h1 : Real.pi * (((-2 * ((k : ℕ) : ℤ) : ℤ)) : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2) = -Real.pi := by
      rw [hkR]; push_cast; field_simp
    rw [h1, rotL_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    ext <;> simp
  exact hpi _

include hχ hm in
theorem rr_ind (t : Bool) {c : Finset Vx} (hc : c ∈ XX) {l : Vx → ℝ} (h : ∑ v ∈ c, l v • rr Q χ m t v = 0) : ∀ v ∈ c, l v = 0 := by
  have hp := pts_ind Q hχ hm hc
  choose co si h1 h2 h3 using fun v : Vx => rr_form Q hχ (m := m) t v
  have e1 : ∑ v ∈ c, (l v * co v) • v.pt = 0 := by
    have := congrArg Prod.fst h
    rw [Prod.fst_sum] at this
    simpa [h2, smul_smul] using this
  have e2 : ∑ v ∈ c, (l v * si v) • v.pt = 0 := by
    have := congrArg Prod.snd h
    rw [Prod.snd_sum] at this
    simpa [h2, smul_smul] using this
  intro v hv
  have g1 := linearIndependent_iff'.1 hp Finset.univ (fun v => l v.1 * co v.1) (by rw [← e1]; exact Finset.sum_coe_sort c fun v => (l v * co v) • v.pt) ⟨v, hv⟩ (Finset.mem_univ _)
  have g2 := linearIndependent_iff'.1 hp Finset.univ (fun v => l v.1 * si v.1) (by rw [← e2]; exact Finset.sum_coe_sort c fun v => (l v * si v) • v.pt) ⟨v, hv⟩ (Finset.mem_univ _)
  dsimp only at g1 g2
  have : l v * (co v ^ 2 + si v ^ 2) = 0 := by linear_combination co v * g1 + si v * g2
  rwa [h1 v, mul_one] at this

end Stable

section Fan
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm2 : 2 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "stp" => fun (n : ℤ) => rotL Q.B (Real.pi * (n : ℝ) / (((m * hh Q : ℕ) : ℝ) + 2))

theorem lft_image (f : Vx → Vx) (g : Bool → Vx → Vx) (b : Bool) (hg : g b = f) (c : Finset Vx) : (c.image (Cop.mk b)).image (lft g) = (c.image f).image (Cop.mk b) := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun v _ => ?_
  simp [lft, hg]

include hm2 in
/-- the reflections map faces to faces, and two cones of one copy meet in the cone of the common face -/
theorem fan_data (hirr : IsIrreducible Q.M) : (∀ c ∈ XX, c.image (R3EVEN.fuR χ m) ∈ XX) ∧ (∀ c ∈ XX, c.image (S12 χ m false) ∈ XX) ∧
    ∀ c ∈ XX, ∀ c' ∈ XX, ∀ x, x ∈ coneOf (ray χ m false) c → x ∈ coneOf (ray χ m false) c' → x ∈ coneOf (ray χ m false) (c ∩ c') := by
  classical
  obtain ⟨Φ, ⟨⟨-, -, -, h4, -⟩, h5, -, h7⟩, h8, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 Q.B Q.G Q.M Q.cs hirr χ m hm2
  have hcone : ∀ (c : Finset Vx) x, x ∈ coneOf (fun a : Cop Bool Vx => ray χ m a.cp a.vx) (c.image (Cop.mk false)) ↔ x ∈ coneOf (ray χ m false) c := by
    intro c x
    have inj : Set.InjOn (Cop.mk false : Vx → Cop Bool Vx) c := fun a _ b _ h => congrArg Cop.vx h
    constructor
    · rintro ⟨l, h1, rfl⟩
      exact ⟨fun v => l ⟨false, v⟩, fun v hv => h1 _ (Finset.mem_image_of_mem _ hv), Finset.sum_image inj⟩
    · rintro ⟨l, h1, rfl⟩
      refine ⟨fun a => l a.vx, fun a ha => ?_, (Finset.sum_image (f := fun a : Cop Bool Vx => l a.vx • ray χ m a.cp a.vx) inj).symm⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact h1 v hv
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc c' hc' x hx hx' => ?_⟩
  · have h := h7 _ ((h5 false c).2 hc)
    rw [lft_image Q (R3EVEN.fuR χ m) _ false rfl] at h
    exact (h5 false _).1 h
  · have h := h8 _ ((h5 false c).2 hc)
    rw [lft_image Q (S12 χ m false) _ false rfl] at h
    exact (h5 false _).1 h
  · have h := h4 _ ((h5 false c).2 hc) _ ((h5 false c').2 hc')
    have hi : c.image (Cop.mk false) ∩ c'.image (Cop.mk false) = (c ∩ c').image (Cop.mk false : Vx → Cop Bool Vx) := by
      rw [Finset.image_inter]; intro a b h; exact congrArg Cop.vx h
    rw [hi] at h
    exact (hcone _ _).1 (h ▸ ⟨(hcone _ _).2 hx, (hcone _ _).2 hx'⟩)

include hχ hm2 in
theorem face_Rit (hirr : IsIrreducible Q.M) (j : ℕ) {c : Finset Vx} (hc : c ∈ XX) : c.image ((R3EVEN.fuR χ m)^[j]) ∈ XX := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    have h := (fan_data Q hm2 hirr).1 _ ih
    rw [Finset.image_image] at h
    rwa [Function.iterate_succ']

include hχ hm2 in
theorem face_G (hirr : IsIrreducible Q.M) (t : Bool) {c : Finset Vx} (hc : c ∈ XX) : c.image (Gt χ m t) ∈ XX := by
  have hm : 1 ≤ m := by omega
  have hS : ∀ c ∈ XX, c.image (R3EVEN.fuS χ m) ∈ XX := by
    intro c hc
    have h := face_Rit Q hχ hm2 hirr m ((fan_data Q hm2 hirr).2.1 c hc)
    rw [Finset.image_image] at h
    convert h using 1
    refine Finset.image_congr fun v hv => ?_
    have hv' := S_vert Q hχ hm (face_vert Q hχ hm hc hv)
    have h1 := (group_rel Q hχ hm hv').1
    have h2 := SGINST.two_le_order Q.cs χ hirr
    have h3 : m ≤ m * χ.order + 2 := by nlinarith
    change _ = (R3EVEN.fuR χ m)^[m] ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v))
    rw [← Function.iterate_add_apply, show m + (m * χ.order + 2 - m) = m * χ.order + 2 by omega, h1]
  cases t
  · exact hS c hc
  · have h := hS _ ((fan_data Q hm2 hirr).1 c hc)
    rw [Finset.image_image] at h
    exact h

include hχ hm2 in
/-- the cones of the turned rays -/
theorem rr_sep (hirr : IsIrreducible Q.M) (t : Bool) {c c' : Finset Vx} (hc : c ∈ XX) (hc' : c' ∈ XX) {x : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)}
    (hx : x ∈ coneOf (rr Q χ m t) c) (hx' : x ∈ coneOf (rr Q χ m t) c') : x ∈ coneOf (rr Q χ m t) (c ∩ c') := by
  have key : ∀ (d : Finset Vx) y, y ∈ coneOf (rr Q χ m t) d ↔ stp (-off m t) y ∈ coneOf (ray χ m false) d := by
    intro d y
    have e : ∀ z, stp (off m t) (stp (-off m t) z) = z := fun z => by rw [stp_add, add_neg_cancel, stp_zero]
    have e' : ∀ z, stp (-off m t) (stp (off m t) z) = z := fun z => by rw [stp_add, neg_add_cancel, stp_zero]
    constructor
    · rintro ⟨l, h1, rfl⟩
      refine ⟨l, h1, ?_⟩
      dsimp only
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul]; congr 1; exact e' _
    · rintro ⟨l, h1, h2⟩
      refine ⟨l, h1, ?_⟩
      have h3 := congrArg (stp (off m t)) h2
      rw [e] at h3
      rw [h3]
      dsimp only
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul]; rfl
  exact (key _ _).2 ((fan_data Q hm2 hirr).2.2 c hc c' hc' _ ((key _ _).1 hx) ((key _ _).1 hx'))

end Fan

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Four
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

local notation "XX" => P1OF.cpfL Q.cs χ m
local notation "Vx" => FUSS.FussVtx Q.B
local notation "gg" => F16.CoxeterSystem.geometricRepresentation Q.cs

variable (χ m) in
/-- `v ↦ G (w v)` -/
noncomputable def Tw (t : Bool) (w : Q.G) (v : Vx) : Vx := Gt χ m t (R3EVEN.fuAct Q.cs w v)

include hχ in
theorem rr_T (hm : 1 ≤ m) (t : Bool) (w : Q.G) {v : Vx} (hv : v ∈ verts XX) : rr Q χ m t (Tw Q χ m t w v) = cjL Q w (rr Q χ m t v) := by
  unfold Tw
  rw [rr_G Q hχ hm t (W_vert Q hχ hm w hv), rr_W Q hχ]
  generalize rr Q χ m t v = z
  obtain ⟨z1, z2⟩ := z
  unfold cj wL cjL
  rw [LinearMap.prodMap_apply, LinearMap.prodMap_apply]
  rfl

theorem pt_T (t : Bool) (w : Q.G) (v : Vx) : (Tw Q χ m t w v).pt = gg w v.pt ∨ (Tw Q χ m t w v).pt = -gg w v.pt := pt_G χ m t _

/-- two independent vectors of a plane span it -/
theorem span_two {U : Submodule ℝ (Q.B →₀ ℝ)} (h2 : Module.finrank ℝ U = 2) {p q : Q.B →₀ ℝ} (hp : p ∈ U) (hq : q ∈ U) (hi : LinearIndependent ℝ ![p, q])
    {y : Q.B →₀ ℝ} (hy : y ∈ U) : ∃ α β : ℝ, y = α • p + β • q := by
  have hle : Submodule.span ℝ (Set.range ![p, q]) ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hp
    · exact hq
  have he := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hi, h2]; simp)
  rw [← he, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, hc⟩ := hy
  exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; rfl⟩

include hχ in
theorem pair_ind (hm : 1 ≤ m) {a b : Vx} (hne : a ≠ b) (hab : ({a, b} : Finset Vx) ∈ XX) : LinearIndependent ℝ ![a.pt, b.pt] := by
  have h := pts_ind Q hχ hm hab
  let e : Fin 2 → ({a, b} : Finset Vx) := ![⟨a, by simp⟩, ⟨b, by simp⟩]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Subtype.val h) hne | exact absurd (congrArg Subtype.val h) hne.symm
  have h2 := h.comp e he
  convert h2 using 1
  ext i; fin_cases i <;> rfl

include hχ in
theorem four_core (hm2 : 2 ≤ m) (hirr : IsIrreducible Q.M) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ)) (h2 : Module.finrank ℝ (Y2 Q.cs A w) = 2)
    (hw : ∀ y ∈ R3EVEN.flat Q.M A, gg w y ∈ R3EVEN.flat Q.M A) {a b : Vx} (hne : a ≠ b) (hab : ({a, b} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ m A)
    (ha : Tw Q χ m t w a = a) (hb : Tw Q χ m t w b = b) (ga : gg w a.pt = a.pt) (gb : gg w b.pt = -b.pt) :
    IsCM (orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m t w)) ∧
      ∀ c ∈ R3EVEN.cpfmY Q.cs χ m A, c.image (Tw Q χ m t w) = c → ∀ v ∈ c, Tw Q χ m t w v = v := by
  have hm : 1 ≤ m := by omega
  obtain ⟨habX, habY⟩ := (mem_Yf Q).1 hab
  have va : a ∈ verts XX := face_vert Q hχ hm habX (by simp)
  have vb : b ∈ verts XX := face_vert Q hχ hm habX (by simp)
  have ya : a.pt ∈ R3EVEN.flat Q.M A := habY a (by simp)
  have yb : b.pt ∈ R3EVEN.flat Q.M A := habY b (by simp)
  have pa0 := pt_ne Q hχ hm va
  have pb0 := pt_ne Q hχ hm vb
  have two : ∀ {x : Q.B →₀ ℝ}, x = -x → x = 0 := fun {x} h => by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨ca, sa, a1, a2, -⟩ := rr_form Q hχ (m := m) t a
  obtain ⟨cb, sb, b1, b2, b3⟩ := rr_form Q hχ (m := m) t b
  have ra := rr_T Q hχ hm t w va
  have rb := rr_T Q hχ hm t w vb
  rw [ha] at ra
  rw [hb] at rb
  have sa0 : sa = 0 := by
    have h := congrArg Prod.snd ra
    rw [a2] at h
    change sa • a.pt = -(gg w (sa • a.pt)) at h
    rw [map_smul, ga] at h
    exact (smul_eq_zero.1 (two h)).resolve_right pa0
  have cb0 : cb = 0 := by
    have h := congrArg Prod.fst rb
    rw [b2] at h
    change cb • b.pt = gg w (cb • b.pt) at h
    rw [map_smul, gb, smul_neg] at h
    exact (smul_eq_zero.1 (two h)).resolve_right pb0
  have hL := b3 cb0
  subst sa0 cb0
  have ca1 : ca * ca = 1 := by nlinarith
  have sb1 : sb * sb = 1 := by nlinarith
  have ca0 : ca ≠ 0 := fun h => by rw [h] at ca1; norm_num at ca1
  have sb0 : sb ≠ 0 := fun h => by rw [h] at sb1; norm_num at sb1
  rw [zero_smul] at a2 b2
  have xa : (rr Q χ m t a).1 ≠ 0 := by rw [a2]; exact smul_ne_zero ca0 pa0
  have xb : (rr Q χ m t b).1 = 0 := by rw [b2]
  have yb0 : (rr Q χ m t b).2 ≠ 0 := by rw [b2]; exact smul_ne_zero sb0 pb0
  -- the half turn
  set N : Vx → Vx := (R3EVEN.fuR χ m)^[(m * hh Q + 2) / 2] with hN
  have nv : ∀ v ∈ verts XX, N v ∈ verts XX ∧ rr Q χ m t (N v) = -rr Q χ m t v := fun v hv => rr_neg Q hχ hm t hL hv
  obtain ⟨va', ra'⟩ := nv a va
  obtain ⟨vb', rb'⟩ := nv b vb
  have fixN : ∀ v ∈ verts XX, Tw Q χ m t w v = v → Tw Q χ m t w (N v) = N v := by
    intro v hv hf
    obtain ⟨h1, h3⟩ := nv v hv
    refine rr_inj Q hχ hm t (G_vert Q hχ hm t (W_vert Q hχ hm w h1)) h1 ?_
    have h4 := rr_T Q hχ hm t w h1
    rw [h3, map_neg, ← rr_T Q hχ hm t w hv, hf, ← h3] at h4
    exact h4
  have fa' := fixN a va ha
  have fb' := fixN b vb hb
  have NNb : N (N b) = b := by
    obtain ⟨h1, h3⟩ := nv _ vb'
    exact rr_inj Q hχ hm t h1 vb (by rw [h3, rb', neg_neg])
  have Ga : Gt χ m t a = a := rr_inj Q hχ hm t (G_vert Q hχ hm t va) va (by rw [rr_G Q hχ hm t va, a2]; unfold cj; simp)
  have Gb : Gt χ m t b = N b := rr_inj Q hχ hm t (G_vert Q hχ hm t vb) vb' (by rw [rr_G Q hχ hm t vb, rb', b2]; unfold cj; simp)
  have x2 : ({a, N b} : Finset Vx) ∈ XX := by
    have h := face_G Q hχ hm2 hirr t habX
    rwa [Finset.image_insert, Finset.image_singleton, Ga, Gb] at h
  have x3 : ({N a, N b} : Finset Vx) ∈ XX := by
    have h := face_Rit Q hχ hm2 hirr ((m * hh Q + 2) / 2) habX
    rwa [Finset.image_insert, Finset.image_singleton] at h
  have x4 : ({N a, b} : Finset Vx) ∈ XX := by
    have h := face_Rit Q hχ hm2 hirr ((m * hh Q + 2) / 2) x2
    rwa [Finset.image_insert, Finset.image_singleton, ← hN, NNb] at h
  have yN : ∀ v : Vx, v.pt ∈ R3EVEN.flat Q.M A → (N v).pt ∈ R3EVEN.flat Q.M A := by
    intro v hv
    rcases pt_Rit χ m ((m * hh Q + 2) / 2) v with h | h
    · rw [hN, h]; exact hv
    · rw [hN, h]; exact Submodule.neg_mem _ hv
  have inY : ∀ {u v : Vx}, ({u, v} : Finset Vx) ∈ XX → u.pt ∈ R3EVEN.flat Q.M A → v.pt ∈ R3EVEN.flat Q.M A → ({u, v} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ m A := by
    intro u v h h1 h3
    refine (mem_Yf Q).2 ⟨h, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h1
    · rw [Finset.mem_singleton.1 hz]; exact h3
  have n2 : a ≠ N b := fun h => xa (by rw [h, rb', Prod.fst_neg, xb, neg_zero])
  have n3 : N a ≠ b := fun h => xa (by have := congrArg Prod.fst ra'; rw [h, xb, Prod.fst_neg] at this; exact neg_eq_zero.1 this.symm)
  have n4 : N a ≠ N b := fun h => xa (by have := congrArg Prod.fst ra'; rw [h, rb', Prod.fst_neg, Prod.fst_neg, xb, neg_zero] at this; exact neg_eq_zero.1 this.symm)
  have n5 : a ≠ N a := fun h => xa (two (by have := congrArg Prod.fst ra'; rwa [← h, Prod.fst_neg] at this))
  have n6 : b ≠ N b := fun h => yb0 (two (by have := congrArg Prod.snd rb'; rwa [← h, Prod.snd_neg] at this))
  -- one stable face lies in one quadrant
  have quad : ∀ c ∈ XX, ∀ u v : Vx, ({u, v} : Finset Vx) ∈ XX → u ≠ v → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      ∑ z ∈ c, rr Q χ m t z = p • rr Q χ m t u + q • rr Q χ m t v → c ⊆ {u, v} := by
    intro c hc u v huv hne' p q hp hq hx z hz
    have h1 : ∑ z ∈ c, rr Q χ m t z ∈ coneOf (rr Q χ m t) c := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
    have h3 : ∑ z ∈ c, rr Q χ m t z ∈ coneOf (rr Q χ m t) {u, v} := by
      refine ⟨fun z => if z = u then p else q, fun z _ => by dsimp only; split_ifs <;> assumption, ?_⟩
      rw [hx, Finset.sum_pair hne']
      simp [hne'.symm]
    obtain ⟨l, -, h5⟩ := rr_sep Q hχ hm2 hirr t hc huv h1 h3
    by_contra hz'
    have h6 : ∑ z ∈ c, (1 - if z ∈ ({u, v} : Finset Vx) then l z else 0) • rr Q χ m t z = 0 := by
      have h7 : ∑ z ∈ c, (if z ∈ ({u, v} : Finset Vx) then l z else 0) • rr Q χ m t z = ∑ z ∈ c ∩ {u, v}, l z • rr Q χ m t z := by
        simp only [ite_smul, zero_smul, Finset.sum_ite_mem]
      rw [Finset.sum_congr rfl fun z _ => _root_.sub_smul (1 : ℝ) _ (rr Q χ m t z), Finset.sum_sub_distrib, h7, ← h5]
      simp
    have h8 := rr_ind Q hχ hm t hc h6 z hz
    rw [if_neg hz'] at h8
    norm_num at h8
  have hpi := pair_ind Q hχ hm hne habX
  have a22 : a.pt ∈ Y2 Q.cs A w := mem_Y2.2 ⟨ya, by rw [ga, ga]⟩
  have b22 : b.pt ∈ Y2 Q.cs A w := mem_Y2.2 ⟨yb, by rw [gb, map_neg, gb, neg_neg]⟩
  have cover : ∀ c ∈ R3EVEN.cpfmY Q.cs χ m A, c.image (Tw Q χ m t w) = c → c ⊆ {a, b} ∨ c ⊆ {a, N b} ∨ c ⊆ {N a, N b} ∨ c ⊆ {N a, b} := by
    intro c hc hT
    obtain ⟨hcX, hcY⟩ := (mem_Yf Q).1 hc
    set x := ∑ z ∈ c, rr Q χ m t z with hx
    have hfix : cjL Q w x = x := by
      rw [hx, map_sum]
      have h := Finset.sum_image (f := fun v => rr Q χ m t v) (OrbitApi.injOn_of_image_eq hT)
      rw [hT] at h
      rw [h]
      exact Finset.sum_congr rfl fun v hv => (rr_T Q hχ hm t w (face_vert Q hχ hm hcX hv)).symm
    have e1 : gg w x.1 = x.1 := congrArg Prod.fst hfix
    have e2 : -gg w x.2 = x.2 := congrArg Prod.snd hfix
    have mY : ∀ z ∈ c, (rr Q χ m t z).1 ∈ R3EVEN.flat Q.M A ∧ (rr Q χ m t z).2 ∈ R3EVEN.flat Q.M A := by
      intro z hz
      obtain ⟨c', s', -, h, -⟩ := rr_form Q hχ (m := m) t z
      rw [h]
      exact ⟨Submodule.smul_mem _ _ (hcY z hz), Submodule.smul_mem _ _ (hcY z hz)⟩
    have x1Y : x.1 ∈ Y2 Q.cs A w := mem_Y2.2 ⟨by rw [hx, Prod.fst_sum]; exact Submodule.sum_mem _ fun z hz => (mY z hz).1, by rw [e1, e1]⟩
    have e2' : gg w x.2 = -x.2 := by rw [← e2, neg_neg]; exact congrArg _ e2
    have x2Y : x.2 ∈ Y2 Q.cs A w := mem_Y2.2 ⟨by rw [hx, Prod.snd_sum]; exact Submodule.sum_mem _ fun z hz => (mY z hz).2, by
      rw [e2', map_neg, e2', neg_neg]⟩
    obtain ⟨α, β, h3⟩ := span_two Q h2 a22 b22 hpi x1Y
    obtain ⟨α', β', h4⟩ := span_two Q h2 a22 b22 hpi x2Y
    have k1 : x.1 = α • a.pt := by
      have h := e1
      rw [h3, map_add, map_smul, map_smul, ga, gb, smul_neg] at h
      have h' : β • b.pt = -(β • b.pt) := (add_left_cancel h).symm
      rw [h3, two h', _root_.add_zero]
    have k2 : x.2 = β' • b.pt := by
      have h := e2'
      rw [h4, map_add, map_smul, map_smul, ga, gb, smul_neg, neg_add] at h
      have h' : α' • a.pt = -(α' • a.pt) := add_right_cancel h
      rw [h4, two h', _root_.zero_add]
    have hxr : x = (α * ca) • rr Q χ m t a + (β' * sb) • rr Q χ m t b := by
      rw [a2, b2]
      ext1
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, _root_.add_zero]
        rw [k1, smul_smul, mul_assoc, ca1, mul_one]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, _root_.zero_add]
        rw [k2, smul_smul, mul_assoc, sb1, mul_one]
    have nn : ∀ (r : ℝ) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)), r • z = (-r) • (-z) := fun r z => by ext <;> simp
    have ea : ∀ r : ℝ, r • rr Q χ m t a = (-r) • rr Q χ m t (N a) := fun r => by rw [ra']; exact nn r _
    have eb : ∀ r : ℝ, r • rr Q χ m t b = (-r) • rr Q χ m t (N b) := fun r => by rw [rb']; exact nn r _
    rcases le_total 0 (α * ca) with p | p <;> rcases le_total 0 (β' * sb) with q | q
    · exact Or.inl (quad c hcX a b habX hne _ _ p q hxr)
    · exact Or.inr (Or.inl (quad c hcX a (N b) x2 n2 _ _ p (neg_nonneg.2 q) (by rw [← eb]; exact hxr)))
    · exact Or.inr (Or.inr (Or.inr (quad c hcX (N a) b x4 n3 _ _ (neg_nonneg.2 p) q (by rw [← ea]; exact hxr))))
    · exact Or.inr (Or.inr (Or.inl (quad c hcX (N a) (N b) x3 n4 _ _ (neg_nonneg.2 p) (neg_nonneg.2 q) (by rw [← ea, ← eb]; exact hxr))))
  refine ⟨cm_orbit_four (Yf_cx Q hχ hm A) hne n2 n3 n4 n5 n6 ha hb fa' fb' hab (inY x2 ya (yN b yb)) (inY x3 (yN a ya) (yN b yb)) (inY x4 (yN a ya) yb) cover,
    fun c hc hT v hv => ?_⟩
  have pick : ∀ {u z : Vx}, c ⊆ {u, z} → Tw Q χ m t w u = u → Tw Q χ m t w z = z → Tw Q χ m t w v = v := by
    intro u z h h1 h3
    rcases Finset.mem_insert.1 (h hv) with rfl | h'
    · exact h1
    · rw [Finset.mem_singleton.1 h']; exact h3
  rcases cover c hc hT with h | h | h | h
  · exact pick h ha hb
  · exact pick h ha fb'
  · exact pick h fa' fb'
  · exact pick h fa' hb

include hχ in
/-- the case of the two eigenvalues `1` and `-1` on the plane `Y_2`, at a level `m ≥ 2` -/
theorem four (hm2 : 2 ≤ m) (hirr : IsIrreducible Q.M) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ)) (h2 : Module.finrank ℝ (Y2 Q.cs A w) = 2)
    (hw : ∀ y ∈ R3EVEN.flat Q.M A, gg w y ∈ R3EVEN.flat Q.M A) (e1 : ∃ y ∈ Y2 Q.cs A w, gg w y ≠ y) (e2 : ∃ y ∈ Y2 Q.cs A w, gg w y ≠ -y)
    (h : ∃ a b : Vx, a ≠ b ∧ ({a, b} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ m A ∧ Tw Q χ m t w a = a ∧ Tw Q χ m t w b = b) :
    IsCM (orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m t w)) ∧
      ∀ c ∈ R3EVEN.cpfmY Q.cs χ m A, c.image (Tw Q χ m t w) = c → ∀ v ∈ c, Tw Q χ m t w v = v := by
  have hm : 1 ≤ m := by omega
  obtain ⟨a, b, hne, hab, ha, hb⟩ := h
  obtain ⟨habX, habY⟩ := (mem_Yf Q).1 hab
  have hT : ({a, b} : Finset Vx).image (Tw Q χ m t w) = {a, b} := by rw [Finset.image_insert, Finset.image_singleton, ha, hb]
  have a22 : a.pt ∈ Y2 Q.cs A w := mem_Y2.2 ⟨habY a (by simp), stable_sq Q hχ hm t w habX hT (by simp)⟩
  have b22 : b.pt ∈ Y2 Q.cs A w := mem_Y2.2 ⟨habY b (by simp), stable_sq Q hχ hm t w habX hT (by simp)⟩
  have sg : ∀ v : Vx, Tw Q χ m t w v = v → gg w v.pt = v.pt ∨ gg w v.pt = -v.pt := by
    intro v hv
    have h := pt_T Q (χ := χ) (m := m) t w v
    rw [hv] at h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (neg_eq_iff_eq_neg.2 h).symm
  have sp := fun y hy => span_two Q h2 a22 b22 (pair_ind Q hχ hm hne habX) (y := y) hy
  rcases sg a ha with ga | ga <;> rcases sg b hb with gb | gb
  · obtain ⟨y, hy, hy'⟩ := e1
    obtain ⟨α, β, rfl⟩ := sp y hy
    exact absurd (by rw [map_add, map_smul, map_smul, ga, gb]) hy'
  · exact four_core Q hχ hm2 hirr t w A h2 hw hne hab ha hb ga gb
  · have hab' : ({b, a} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ m A := by rwa [Finset.pair_comm]
    exact four_core Q hχ hm2 hirr t w A h2 hw hne.symm hab' hb ha gb ga
  · obtain ⟨y, hy, hy'⟩ := e2
    obtain ⟨α, β, rfl⟩ := sp y hy
    exact absurd (by rw [map_add, map_smul, map_smul, ga, gb]; module) hy'

end Four

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Emb
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

/-- the reflections on coded pairs -/
noncomputable def GG (m : ℕ) : Bool → Lb × (Q.B →₀ ℝ) → Lb × (Q.B →₀ ℝ)
  | false => SS Q m true
  | true => TT (Q := Q) (m := m) true

theorem GG_lab {m : ℕ} (hm : 1 ≤ m) (t : Bool) {u : Lb × (Q.B →₀ ℝ)} (hu : Lab Q m true u.1) : Lab Q m true (GG Q m t u).1 := by
  cases t
  · exact SS_lab hu
  · exact SS_lab (RR_lab hm hu)

include hχ in
theorem G_cv {m : ℕ} (hm : 1 ≤ m) (t : Bool) {u : Lb × (Q.B →₀ ℝ)} (hu : Lab Q m true u.1) : Gt χ m t (cv Q m u) = cv Q m (GG Q m t u) := by
  cases t
  · exact fuS_cv (rl Q hχ) hm hu
  · exact fuT_cv (rl Q hχ) hm hu

include hχ in
theorem Tw_cv {m : ℕ} (hm : 1 ≤ m) (t : Bool) (w : Q.G) {x : Lb} (hx : Lab Q m true x) (p : Q.B →₀ ℝ) :
    Tw Q χ m t w (cv Q m (x, p)) = cv Q m (GG Q m t (x, grp Q w p)) := by
  unfold Tw
  exact G_cv Q hχ hm t (u := (x, grp Q w p)) hx

theorem cv_inj {m : ℕ} {u u' : Lb × (Q.B →₀ ℝ)} (h : Lab Q m true u.1) (h' : Lab Q m true u'.1) (he : cv Q m u = cv Q m u') : u = u' := by
  have h1 : icode Q m u.1 = icode Q m u'.1 := Prod.ext (congrArg FUSS.FussVtx.root he) (congrArg FUSS.FussVtx.colour he)
  exact Prod.ext (icode_inj_d h h' h1) (congrArg FUSS.FussVtx.pt he)

/-- the labels that cannot occur in a stable face at an odd level -/
def Bad (m : ℕ) : Bool → Lb → Prop
  | false => fun x => Sn Q true x.1 ∧ x.2 ≤ m
  | true => fun x => Fst Q true x.1 ∧ m ≤ x.2

theorem not_sn_col {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) : ¬ Sn Q true (col Q true b) := by
  rintro ⟨i, hi, he⟩
  have h := col_simple Q hi
  rw [← he, col_col] at h
  exact not_both Q (simple_pos Q i) (by rw [← he, ← h]; exact hb)

/-- `T` on the colour `m` -/
theorem TT_ord {m : ℕ} (hm : 1 ≤ m) {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (hf : ¬ Fst Q true b) (p : Q.B →₀ ℝ) :
    TT (Q := Q) (m := m) true ((b, m), p) = ((col Q false b, m), -p) := by
  unfold TT
  rw [RR_ord_m hf hm]
  rw [show (!true) = false from rfl]
  by_cases hs : Sn Q true (col Q false b)
  · rw [ite_eq_left hs, SS_snd hs (Nat.zero_le m)]
    simp
  · have hp : IsPosRoot Q (col Q false b) := by
      have h := ord_pos (d := true) Q hb hf
      rwa [show (!true) = false from rfl] at h
    rw [ite_eq_right hs, SS_ord (not_sn_col Q hp) hm, col_col]
    rfl

theorem bad_move {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (t : Bool) {x : Lb} (hx : Lab Q m true x) (hb : Bad Q m t x) (p : Q.B →₀ ℝ) :
    ∃ c' q, GG Q m t (x, p) = ((x.1, c'), q) ∧ c' ≠ x.2 := by
  obtain ⟨b, c⟩ := x
  obtain ⟨k, hk⟩ := ho
  have h1 := lab_le Q m hx
  cases t
  · obtain ⟨h2, h3⟩ := hb
    dsimp only at h1 h2 h3 ⊢
    exact ⟨_, _, SS_snd h2 h3 p, by omega⟩
  · obtain ⟨h2, h3⟩ := hb
    dsimp only at h1 h2 h3 ⊢
    change ∃ c' q, SS Q m true (RR Q m true ((b, c), p)) = ((b, c'), q) ∧ c' ≠ c
    rcases (show c = m ∨ c = m + 1 by omega) with rfl | rfl
    · rw [RR_fst_m h2 hm, SS_last]
      exact ⟨_, _, rfl, by omega⟩
    · rw [RR_fst_last h2, SS_ord (not_sn_col Q (lab_pos Q m hx)) hm, col_col]
      exact ⟨_, _, rfl, by omega⟩

theorem self_E {b : Q.B →₀ ℝ} (h : Sn Q true b ∨ Fst Q true b) : E Q true b b ≠ 0 := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [E_second Q hi, simple_self]; norm_num
  · rw [E_first Q hj, simple_self]; norm_num

theorem no_rel {b : Q.B →₀ ℝ} (h : Sn Q true b ∨ Fst Q true b) {c c' : ℕ} (hc : c' ≠ c) : ¬ P1MK.Rel Q true (b, c) (b, c') := by
  rintro ⟨h1, h2, -⟩
  dsimp only at h1 h2
  rcases Nat.lt_or_gt_of_ne hc with h3 | h3
  · exact self_E Q h (h2 h3)
  · exact self_E Q h (h1 h3)

include hχ in
/-- a stable face at an odd level has no bad label -/
theorem stable_form {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (t : Bool) (w : Q.G) {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ m) (hT : c.image (Tw Q χ m t w) = c) :
    ∃ g z, Face Q m true g ∧ c = g.image (fun y => cv Q m (y, grp Q z (vec Q m true y))) ∧ ∀ x ∈ g, ¬ Bad Q m t x := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm c).1 hc
  refine ⟨g, z, hg, rfl, fun x hx hb => ?_⟩
  have h1 := OrbitApi.mem_of_image_eq hT (Finset.mem_image_of_mem _ hx)
  obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h1
  rw [Tw_cv Q hχ hm t w (hg.1 x hx)] at he
  have h2 := cv_inj Q (u := (y, _)) (hg.1 y hy) (GG_lab Q hm t (u := (x, _)) (hg.1 x hx)) he
  obtain ⟨c', q, h3, h4⟩ := bad_move Q hm ho t (hg.1 x hx) hb (grp Q w (grp Q z (vec Q m true x)))
  rw [h3] at h2
  have h5 : y = (x.1, c') := congrArg Prod.fst h2
  subst h5
  refine no_rel Q ?_ h4 (hg.2 x hx _ hy fun h => h4 (congrArg Prod.snd h).symm)
  cases t
  · exact Or.inl hb.1
  · exact Or.inr hb.1

/-- the labels of level one that can occur in a stable face -/
def Good (t : Bool) (y : Lb) : Prop := Lab Q 1 true y ∧ ¬ Bad Q 1 t y

/-- the colour of level `2 k + 1` that belongs to a colour of level one -/
def kc (k : ℕ) (t : Bool) (c : ℕ) : ℕ := if t then (if c = 0 then k else if c = 1 then 2 * k + 1 else 2 * k + 2) else (if c = 0 then 0 else if c = 1 then k + 1 else 2 * k + 2)

variable {Q} in
/-- the label map -/
def kap (k : ℕ) (t : Bool) (y : Lb) : Lb := (y.1, kc k t y.2)

variable {Q} in
/-- its sign on the points -/
noncomputable def sg (t : Bool) (y : Lb) : ℝ := if t = true ∧ y.2 = 0 then -1 else 1

theorem sg_sq (t : Bool) (y : Lb) : sg t y * sg t y = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_ne (t : Bool) (y : Lb) : sg t y ≠ 0 := fun h => by have := sg_sq Q t y; rw [h] at this; norm_num at this

theorem good_S {y : Lb} (h : Good Q false y) : (Fst Q true y.1 ∧ y.2 = 2) ∨ (IsPosRoot Q y.1 ∧ ¬ Sn Q true y.1 ∧ y.2 = 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases h1 with ⟨a, b, c⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inr ⟨a, fun h => h2 ⟨h, c⟩, by omega⟩
  · exact absurd ⟨h1, by omega⟩ h2
  · exact Or.inl ⟨h1, h0⟩

theorem good_T {y : Lb} (h : Good Q true y) : (Sn Q true y.1 ∧ y.2 = 0) ∨ (IsPosRoot Q y.1 ∧ ¬ Fst Q true y.1 ∧ y.2 = 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases h1 with ⟨a, b, c⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inr ⟨a, fun h => h2 ⟨h, b⟩, by omega⟩
  · exact Or.inl ⟨h1, h0⟩
  · exact absurd ⟨h1, by omega⟩ h2

theorem kc_lt {k : ℕ} (hk : 1 ≤ k) (t : Bool) {c c' : ℕ} (h : c ≤ 2) (h' : c' ≤ 2) : (kc k t c < kc k t c' ↔ c < c') ∧ (kc k t c = kc k t c' ↔ c = c') := by
  unfold kc
  cases t <;> interval_cases c <;> interval_cases c' <;> simp <;> omega

theorem kap_lab {k : ℕ} (hk : 1 ≤ k) (t : Bool) {y : Lb} (h : Good Q t y) : Lab Q (2 * k + 1) true (kap k t y) := by
  obtain ⟨b, c⟩ := y
  cases t
  · rcases good_S Q h with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
    · exact Or.inr (Or.inr ⟨by simp [kap, kc], h1⟩)
    · exact Or.inl ⟨h1, by simp [kap, kc], by simp [kap, kc]; omega⟩
  · rcases good_T Q h with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
    · obtain ⟨i, hi, rfl⟩ := h1
      exact Or.inl ⟨simple_pos Q i, by simpa [kap, kc] using hk, by simp [kap, kc]; omega⟩
    · exact Or.inl ⟨h1, by simp [kap, kc], by simp [kap, kc]⟩

theorem kap_vec {k : ℕ} (hk : 1 ≤ k) (t : Bool) {y : Lb} (h : Good Q t y) : vec Q (2 * k + 1) true (kap k t y) = sg t y • vec Q 1 true y := by
  obtain ⟨b, c⟩ := y
  unfold vec
  cases t
  · rcases good_S Q h with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
    · simp [kap, kc, sg]
    · rw [if_pos (by simp [kap, kc]; omega), if_pos (by simp)]; simp [kap, sg]
  · rcases good_T Q h with ⟨h1, h2⟩ | ⟨h1, -, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
    · rw [if_pos (by simp [kap, kc]; omega), if_neg (by simp)]; simp [kap, sg]
    · rw [if_pos (by simp [kap, kc]), if_pos (by simp)]; simp [kap, sg]

theorem good_le {t : Bool} {y : Lb} (h : Good Q t y) : y.2 ≤ 2 := lab_le Q 1 h.1

theorem kap_rel {k : ℕ} (hk : 1 ≤ k) (t : Bool) {y y' : Lb} (h : Good Q t y) (h' : Good Q t y') : P1MK.Rel Q true (kap k t y) (kap k t y') ↔ P1MK.Rel Q true y y' := by
  have h1 := kc_lt hk t (good_le Q h) (good_le Q h')
  have h2 := kc_lt hk t (good_le Q h') (good_le Q h)
  unfold P1MK.Rel kap
  dsimp only
  rw [h1.1, h1.2, h2.1]

theorem kap_inj {k : ℕ} (hk : 1 ≤ k) (t : Bool) {y y' : Lb} (h : Good Q t y) (h' : Good Q t y') (he : kap k t y = kap k t y') : y = y' :=
  by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  exact Prod.ext h1 ((kc_lt hk t (good_le Q h) (good_le Q h')).2.1 h2)

theorem GG_kap {k : ℕ} (hk : 1 ≤ k) (t : Bool) {y : Lb} (h : Good Q t y) (p : Q.B →₀ ℝ) :
    GG Q (2 * k + 1) t (kap k t y, sg t y • p) = (kap k t (GG Q 1 t (y, p)).1, sg t (GG Q 1 t (y, p)).1 • (GG Q 1 t (y, p)).2) := by
  obtain ⟨b, c⟩ := y
  cases t
  · change SS Q (2 * k + 1) true _ = (kap k false (SS Q 1 true ((b, c), p)).1, sg false (SS Q 1 true ((b, c), p)).1 • (SS Q 1 true ((b, c), p)).2)
    rcases good_S Q h with ⟨h1, h2⟩ | ⟨h1, h3, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
    · have e1 : SS Q 1 true ((b, 2), p) = ((b, 2), p) := SS_last true b p
      have e2 : kap k false (b, 2) = (b, 2 * k + 1 + 1) := by simp [kap, kc]
      rw [e1, e2, SS_last]
    · dsimp only at h3
      have e2 : ∀ b : Q.B →₀ ℝ, kap k false (b, 1) = (b, k + 1) := fun b => by simp [kap, kc]
      have e3 : ∀ b : Q.B →₀ ℝ, sg false (b, 1) = 1 := fun b => by simp [sg]
      rw [SS_ord h3 le_rfl, e2, SS_ord h3 (by omega), show 1 + 1 - 1 = 1 from rfl, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega]
      dsimp only
      rw [e2, e3, e3, one_smul, one_smul]
  · change TT (Q := Q) (m := 2 * k + 1) true _ = (kap k true (TT (Q := Q) (m := 1) true ((b, c), p)).1, sg true (TT (Q := Q) (m := 1) true ((b, c), p)).1 • (TT (Q := Q) (m := 1) true ((b, c), p)).2)
    rcases good_T Q h with ⟨h1, h2⟩ | ⟨h1, h3, h2⟩ <;> dsimp only at h1 h2 <;> subst h2
    · have e1 : TT (Q := Q) (m := 1) true ((b, 0), p) = ((b, 0), p) := by
        unfold TT; rw [RR_zero, SS_snd h1 le_rfl]; simp
      have e2 : kap k true (b, 0) = (b, k) := by simp [kap, kc]
      have e3 : sg true (b, 0) = -1 := by simp [sg]
      rw [e1]
      dsimp only
      rw [e2, e3]
      unfold TT
      rw [RR_mid true _ _ hk (by omega), SS_snd h1 (by omega), show 2 * k + 1 - (k + 1) = k by omega, if_neg (by omega)]
    · dsimp only at h3
      have e2 : ∀ b : Q.B →₀ ℝ, kap k true (b, 1) = (b, 2 * k + 1) := fun b => by simp [kap, kc]
      have e3 : ∀ b : Q.B →₀ ℝ, sg true (b, 1) = 1 := fun b => by simp [sg]
      rw [TT_ord Q le_rfl h1 h3]
      dsimp only
      rw [e2, e2, e3, e3, TT_ord Q (by omega) h1 h3, one_smul, one_smul]

/-- a fixed vertex at level `2 k + 1` comes from a fixed vertex at level one -/
theorem fix_kap {k : ℕ} (hk : 1 ≤ k) (t : Bool) {x : Lb} (hx : Lab Q (2 * k + 1) true x) (hb : ¬ Bad Q (2 * k + 1) t x) {q p : Q.B →₀ ℝ}
    (hf : GG Q (2 * k + 1) t (x, q) = (x, p)) : ∃ y, Good Q t y ∧ kap k t y = x ∧ GG Q 1 t (y, sg t y • q) = (y, sg t y • p) := by
  obtain ⟨b, c⟩ := x
  have hle := lab_le Q _ hx
  have hpos := lab_pos Q _ hx
  dsimp only at hle hpos
  cases t
  · have hf' : SS Q (2 * k + 1) true ((b, c), q) = ((b, c), p) := hf
    have e3 : ∀ c : ℕ, sg false (b, c) = 1 := fun c => by simp [sg]
    by_cases hc : c = 2 * k + 1 + 1
    · subst hc
      rw [SS_last] at hf'
      have hqp : q = p := congrArg Prod.snd hf'
      have hF : Fst Q true b := by
        rcases hx with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · dsimp only at h; omega
        · dsimp only at h; omega
        · exact h
      refine ⟨(b, 2), ⟨Or.inr (Or.inr ⟨rfl, hF⟩), fun h => by have := h.2; dsimp only at this; omega⟩, by simp [kap, kc], ?_⟩
      rw [hqp]
      exact SS_last true b _
    · have hS : ¬ Sn Q true b := fun h => hb ⟨h, by dsimp only; omega⟩
      rw [SS_ord hS (by omega)] at hf'
      have h1 : col Q true b = b := congrArg (fun u => u.1.1) hf'
      have h2 : 2 * k + 1 + 1 - c = c := congrArg (fun u => u.1.2) hf'
      have h3 : -q = p := congrArg Prod.snd hf'
      refine ⟨(b, 1), ⟨Or.inl ⟨hpos, le_rfl, le_rfl⟩, fun h => hS h.1⟩, by simp [kap, kc]; omega, ?_⟩
      change SS Q 1 true _ = _
      rw [e3, one_smul, one_smul, SS_ord hS le_rfl, h1, h3]
  · have hf' : TT (Q := Q) (m := 2 * k + 1) true ((b, c), q) = ((b, c), p) := hf
    by_cases h0 : c = 0
    · subst h0
      exfalso
      have hS : Sn Q true b := by
        rcases hx with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · dsimp only at h; omega
        · exact h
        · dsimp only at h; omega
      unfold TT at hf'
      rw [RR_zero, SS_snd hS (by omega)] at hf'
      have h2 : 2 * k + 1 - 1 = 0 := congrArg (fun u => u.1.2) hf'
      omega
    by_cases hc : c < 2 * k + 1
    · unfold TT at hf'
      rw [RR_mid true _ _ (by omega) hc] at hf'
      by_cases hS : Sn Q true b
      · rw [SS_snd hS (by omega)] at hf'
        have h2 : 2 * k + 1 - (c + 1) = c := congrArg (fun u => u.1.2) hf'
        have h3 : (if c + 1 = 0 ∨ c + 1 = 2 * k + 1 then -q else q) = p := congrArg Prod.snd hf'
        rw [if_neg (by omega)] at h3
        refine ⟨(b, 0), ⟨Or.inr (Or.inl ⟨rfl, hS⟩), fun h => by have := h.2; dsimp only at this; omega⟩, by simp [kap, kc]; omega, ?_⟩
        change TT (Q := Q) (m := 1) true _ = _
        unfold TT
        rw [RR_zero, SS_snd hS le_rfl, h3]
        simp
      · rw [SS_ord hS (by omega)] at hf'
        have h2 : 2 * k + 1 + 1 - (c + 1) = c := congrArg (fun u => u.1.2) hf'
        omega
    · have hF : ¬ Fst Q true b := fun h => hb ⟨h, by dsimp only; omega⟩
      have hc' : c = 2 * k + 1 := by
        rcases hx with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · dsimp only at h; omega
        · dsimp only at h; omega
        · exact absurd h hF
      subst hc'
      rw [TT_ord Q (by omega) hpos hF] at hf'
      have h1 : col Q false b = b := congrArg (fun u => u.1.1) hf'
      have h3 : -q = p := congrArg Prod.snd hf'
      have e3 : sg true (b, 1) = 1 := by simp [sg]
      refine ⟨(b, 1), ⟨Or.inl ⟨hpos, le_rfl, le_rfl⟩, fun h => hF h.1⟩, by simp [kap, kc], ?_⟩
      change TT (Q := Q) (m := 1) true _ = _
      rw [e3, one_smul, one_smul, TT_ord Q le_rfl hpos hF, h1, h3]

end Emb

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Iso
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ
local notation "gg" => F16.CoxeterSystem.geometricRepresentation Q.cs

open Classical in
/-- the vertex map from level one to level `2 k + 1` -/
noncomputable def psi (k : ℕ) (t : Bool) (v : Vx) : Vx :=
  if h : ∃ u : Lb × (Q.B →₀ ℝ), Good Q t u.1 ∧ v = cv Q 1 u then cv Q (2 * k + 1) (kap k t h.choose.1, sg t h.choose.1 • h.choose.2) else v

theorem psi_cv (k : ℕ) (t : Bool) {y : Lb} (hy : Good Q t y) (p : Q.B →₀ ℝ) : psi Q k t (cv Q 1 (y, p)) = cv Q (2 * k + 1) (kap k t y, sg t y • p) := by
  have h : ∃ u : Lb × (Q.B →₀ ℝ), Good Q t u.1 ∧ cv Q 1 (y, p) = cv Q 1 u := ⟨(y, p), hy, rfl⟩
  have h1 := h.choose_spec
  have h2 : (y, p) = h.choose := cv_inj Q (u := (y, p)) hy.1 h1.1.1 h1.2
  unfold psi
  rw [dif_pos h, ← h2]

variable {k : ℕ} (hk : 1 ≤ k) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ))

include hχ in
/-- the vertices of a stable face at level one -/
theorem lvl1 {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hT : c.image (Tw Q χ 1 t w) = c) {v : Vx} (hv : v ∈ c) : ∃ y p, Good Q t y ∧ v = cv Q 1 (y, p) := by
  obtain ⟨g, z, hg, rfl, hb⟩ := stable_form Q hχ le_rfl odd_one t w hc hT
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨y, _, ⟨hg.1 y hy, hb y hy⟩, rfl⟩

include hχ hk in
theorem psi_comm {c : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hT : c.image (Tw Q χ 1 t w) = c) {v : Vx} (hv : v ∈ c) :
    Tw Q χ (2 * k + 1) t w (psi Q k t v) = psi Q k t (Tw Q χ 1 t w v) := by
  obtain ⟨y, p, hy, rfl⟩ := lvl1 Q hχ t w hc hT hv
  obtain ⟨y', p', hy', he⟩ := lvl1 Q hχ t w hc hT (OrbitApi.mem_of_image_eq hT hv)
  rw [Tw_cv Q hχ le_rfl t w hy.1] at he
  have h1 := cv_inj Q (u' := (y', p')) (GG_lab Q le_rfl t (u := (y, grp Q w p)) hy.1) hy'.1 he
  rw [psi_cv Q k t hy, Tw_cv Q hχ (by omega) t w (kap_lab Q hk t hy), map_smul, GG_kap Q hk t hy, Tw_cv Q hχ le_rfl t w hy.1, h1, psi_cv Q k t hy']

include hχ hk in
theorem psi_inj {c c' : Finset Vx} (hc : c ∈ P1OF.cpfL Q.cs χ 1) (hT : c.image (Tw Q χ 1 t w) = c) (hc' : c' ∈ P1OF.cpfL Q.cs χ 1) (hT' : c'.image (Tw Q χ 1 t w) = c')
    {v v' : Vx} (hv : v ∈ c) (hv' : v' ∈ c') (he : psi Q k t v = psi Q k t v') : v = v' := by
  obtain ⟨y, p, hy, rfl⟩ := lvl1 Q hχ t w hc hT hv
  obtain ⟨y', p', hy', rfl⟩ := lvl1 Q hχ t w hc' hT' hv'
  rw [psi_cv Q k t hy, psi_cv Q k t hy'] at he
  have h := cv_inj Q (u := (_, _)) (u' := (_, _)) (kap_lab Q hk t hy) (kap_lab Q hk t hy') he
  have h1 := kap_inj Q hk t hy hy' (congrArg Prod.fst h)
  subst h1
  have h2 : sg t y • p = sg t y • p' := congrArg Prod.snd h
  rw [smul_right_injective _ (sg_ne Q t y) h2]

include hχ hk in
theorem psi_face {c : Finset Vx} (hc : c ∈ R3EVEN.cpfmY Q.cs χ 1 A) (hT : c.image (Tw Q χ 1 t w) = c) :
    c.image (psi Q k t) ∈ R3EVEN.cpfmY Q.cs χ (2 * k + 1) A ∧ (c.image (psi Q k t)).image (Tw Q χ (2 * k + 1) t w) = c.image (psi Q k t) := by
  obtain ⟨hcX, hcY⟩ := (mem_Yf Q).1 hc
  refine ⟨(mem_Yf Q).2 ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨g, z, hg, he, hb⟩ := stable_form Q hχ le_rfl odd_one t w hcX hT
    have hG : ∀ y ∈ g, Good Q t y := fun y hy => ⟨hg.1 y hy, hb y hy⟩
    refine (mem_cpfL_d Q (2 * k + 1) (rl Q hχ) (by omega) _).2 ⟨g.image (kap k t), z, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact kap_lab Q hk t (hG y hy)
    · intro x hx x' hx' hne
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hx'
      exact (kap_rel Q hk t (hG y hy) (hG y' hy')).2 (hg.2 y hy y' hy' fun h => hne (by rw [h]))
    · rw [he, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun y hy => ?_
      have hy' := hG y hy
      change psi Q k t (cv Q 1 (y, _)) = cv Q (2 * k + 1) (kap k t y, _)
      rw [psi_cv Q k t hy', kap_vec Q hk t hy', map_smul]
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, p, hy, rfl⟩ := lvl1 Q hχ t w hcX hT hu
    rw [psi_cv Q k t hy]
    exact Submodule.smul_mem _ _ (hcY _ hu)
  · rw [Finset.image_image]
    conv_rhs => rw [← hT, Finset.image_image]
    exact Finset.image_congr fun v hv => psi_comm Q hχ hk t w hcX hT hv

include hχ hk in
/-- if each vertex of each stable face at level `2 k + 1` is fixed, the orbit complexes at level one and at level `2 k + 1` are isomorphic -/
theorem level_iso (hfix : ∀ c ∈ R3EVEN.cpfmY Q.cs χ (2 * k + 1) A, c.image (Tw Q χ (2 * k + 1) t w) = c → ∀ v ∈ c, Tw Q χ (2 * k + 1) t w v = v) :
    SimpIso (orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 t w)) (orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) t w)) := by
  have h1m : 1 ≤ 2 * k + 1 := by omega
  refine orbit_iso (Yf_cx Q hχ le_rfl A) (Yf_cx Q hχ h1m A) (psi Q k t)
    (fun c hc hT c' hc' hT' v hv v' hv' he => psi_inj Q hχ hk t w ((mem_Yf Q).1 hc).1 hT ((mem_Yf Q).1 hc').1 hT' hv hv' he)
    (fun c hc hT => psi_face Q hχ hk t w A hc hT) fun c' hc' hT' => ?_
  obtain ⟨hcX, hcY⟩ := (mem_Yf Q).1 hc'
  obtain ⟨g', z, hg, he, hb⟩ := stable_form Q hχ h1m ⟨k, rfl⟩ t w hcX hT'
  have key : ∀ x ∈ g', ∃ y, Good Q t y ∧ kap k t y = x ∧ GG Q 1 t (y, sg t y • grp Q w (grp Q z (vec Q (2 * k + 1) true x))) = (y, sg t y • grp Q z (vec Q (2 * k + 1) true x)) := by
    intro x hx
    have h1 := hfix c' hc' hT' (cv Q (2 * k + 1) (x, grp Q z (vec Q (2 * k + 1) true x))) (by rw [he]; exact Finset.mem_image_of_mem _ hx)
    rw [Tw_cv Q hχ h1m t w (hg.1 x hx)] at h1
    exact fix_kap Q hk t (hg.1 x hx) (hb x hx) (cv_inj Q (u' := (x, _)) (GG_lab Q h1m t (u := (x, _)) (hg.1 x hx)) (hg.1 x hx) h1)
  choose! F hF using key
  have hvec : ∀ x ∈ g', grp Q z (vec Q 1 true (F x)) = sg t (F x) • grp Q z (vec Q (2 * k + 1) true x) := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hF x hx
    have h3 := kap_vec Q hk t h1
    rw [h2] at h3
    rw [h3, map_smul, smul_smul, sg_sq, one_smul]
  have him : ∀ x ∈ g', psi Q k t (cv Q 1 (F x, grp Q z (vec Q 1 true (F x)))) = cv Q (2 * k + 1) (x, grp Q z (vec Q (2 * k + 1) true x)) := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hF x hx
    rw [psi_cv Q k t h1, h2, hvec x hx, smul_smul, sg_sq, one_smul]
  let c : Finset Vx := (g'.image F).image fun y => cv Q 1 (y, grp Q z (vec Q 1 true y))
  have memc : ∀ v ∈ c, ∃ x ∈ g', v = cv Q 1 (F x, grp Q z (vec Q 1 true (F x))) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, rfl⟩
  refine ⟨c, (mem_Yf Q).2 ⟨(mem_cpfL_d Q 1 (rl Q hχ) le_rfl _).2 ⟨g'.image F, z, ⟨?_, ?_⟩, rfl⟩, ?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (hF x hx).1.1
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    have h1 := hg.2 x hx x' hx' fun h => hne (by rw [h])
    rw [← (hF x hx).2.1, ← (hF x' hx').2.1] at h1
    exact (kap_rel Q hk t (hF x hx).1 (hF x' hx').1).1 h1
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := memc v hv
    change grp Q z (vec Q 1 true (F x)) ∈ _
    rw [hvec x hx]
    refine Submodule.smul_mem _ _ ?_
    exact hcY (cv Q (2 * k + 1) (x, grp Q z (vec Q (2 * k + 1) true x))) (by rw [he]; exact Finset.mem_image_of_mem _ hx)
  · conv_rhs => rw [← Finset.image_id (s := c)]
    refine Finset.image_congr fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := memc v hv
    rw [Tw_cv Q hχ le_rfl t w (hF x hx).1.1, hvec x hx, map_smul, (hF x hx).2.2]
    rfl
  · rw [he, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x hx => him x hx

end Iso

section P1
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (hirr : IsIrreducible Q.M)

local notation "Vx" => FUSS.FussVtx Q.B
local notation "gg" => F16.CoxeterSystem.geometricRepresentation Q.cs

include hχ in
/-- (b): if `w = 1` or `w = -1` on `Y_2`, each vertex of each stable face is fixed, at each level -/
theorem fix_of_sign {m : ℕ} (hm : 1 ≤ m) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ))
    (h : (∀ y ∈ Y2 Q.cs A w, gg w y = y) ∨ ∀ y ∈ Y2 Q.cs A w, gg w y = -y) :
    ∀ c ∈ R3EVEN.cpfmY Q.cs χ m A, c.image (Tw Q χ m t w) = c → ∀ v ∈ c, Tw Q χ m t w v = v := by
  intro c hc hT v hv
  obtain ⟨hcX, hcY⟩ := (mem_Yf Q).1 hc
  have h1 : v.pt ∈ Y2 Q.cs A w := mem_Y2.2 ⟨hcY v hv, stable_sq Q hχ hm t w hcX hT hv⟩
  refine pt_sep Q hχ hm hcX (OrbitApi.mem_of_image_eq hT hv) hv ?_
  rcases pt_T Q (χ := χ) (m := m) t w v with h2 | h2 <;> rcases h with h | h <;> rw [h2, h _ h1] <;> simp

include hχ in
/-- if no two fixed vertices make a face, the orbit complex is Cohen-Macaulay, at each level -/
theorem small_cm {m : ℕ} (hm : 1 ≤ m) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ)) (h2 : Module.finrank ℝ (Y2 Q.cs A w) ≤ 2)
    (h : ¬ ∃ a b : Vx, a ≠ b ∧ ({a, b} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ m A ∧ Tw Q χ m t w a = a ∧ Tw Q χ m t w b = b) :
    IsCM (orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m t w)) :=
  no_two (Yf_cx Q hχ hm A) h fun _ hc hT => (stable_card Q hχ hm t w A hc hT).trans h2

include hχ in

theorem part_a {m : ℕ} (hm : 1 ≤ m) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ)) (h1 : Module.finrank ℝ (Y2 Q.cs A w) ≤ 1) :
    IsCM (orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m t w)) := by
  refine small_cm Q hχ hm t w A (h1.trans one_le_two) ?_
  rintro ⟨a, b, hne, hab, ha, hb⟩
  have h := (stable_card Q hχ hm t w A hab (by
    change ({a, b} : Finset Vx).image (Tw Q χ m t w) = _
    rw [Finset.image_insert, Finset.image_singleton, ha, hb])).trans h1
  rw [Finset.card_pair hne] at h
  omega

include hχ hirr in
/-- (c), and the isomorphism with level one if there is an edge -/
theorem part_c {m : ℕ} (hm : 1 ≤ m) (t : Bool) (w : Q.G) (A : Set (Q.B →₀ ℝ)) (h2 : Module.finrank ℝ (Y2 Q.cs A w) = 2)
    (hw : ∀ y ∈ R3EVEN.flat Q.M A, gg w y ∈ R3EVEN.flat Q.M A) (e1 : ∃ y ∈ Y2 Q.cs A w, gg w y ≠ y) (e2 : ∃ y ∈ Y2 Q.cs A w, gg w y ≠ -y) :
    IsCM (orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m t w)) := by
  by_cases hm2 : 2 ≤ m
  · by_cases h : ∃ a b : Vx, a ≠ b ∧ ({a, b} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ m A ∧ Tw Q χ m t w a = a ∧ Tw Q χ m t w b = b
    · exact (four Q hχ hm2 hirr t w A h2 hw e1 e2 h).1
    · exact small_cm Q hχ hm t w A h2.le h
  · obtain rfl : m = 1 := by omega
    by_cases h : ∃ a b : Vx, a ≠ b ∧ ({a, b} : Finset Vx) ∈ R3EVEN.cpfmY Q.cs χ 1 A ∧ Tw Q χ 1 t w a = a ∧ Tw Q χ 1 t w b = b
    · obtain ⟨a, b, hne, hab, ha, hb⟩ := h
      have hT : ({a, b} : Finset Vx).image (Tw Q χ 1 t w) = {a, b} := by rw [Finset.image_insert, Finset.image_singleton, ha, hb]
      have habX := ((mem_Yf Q).1 hab).1
      have h3 := four Q hχ (m := 2 * 1 + 1) (by omega) hirr t w A h2 hw e1 e2 ⟨psi Q 1 t a, psi Q 1 t b,
        fun he => hne (psi_inj Q hχ le_rfl t w habX hT habX hT (by simp) (by simp) he),
        by have h := (psi_face Q hχ le_rfl t w A hab hT).1; rwa [Finset.image_insert, Finset.image_singleton] at h,
        by rw [psi_comm Q hχ le_rfl t w habX hT (by simp), ha], by rw [psi_comm Q hχ le_rfl t w habX hT (by simp), hb]⟩
      exact (F16.Glue.simpIso_isCM _ _ (level_iso Q hχ le_rfl t w A h3.2)).2 h3.1
    · exact small_cm Q hχ le_rfl t w A h2.le h

end P1

/-- dimension of `Y_2` at most two. For every finite irreducible Coxeter system, both colourings, both reflections `S` and `T`, every flat `Y` (of a set `A` of roots) and every
`w` with `w Y ⊆ Y`; `Y_2 = {y ∈ Y : w (w y) = y}`:
(a) if `dim Y_2 ≤ 1`, the orbit complex at every level `m ≥ 1` is pure and Cohen-Macaulay;
(b) if `w = 1` on `Y_2` or `w = -1` on `Y_2` (any dimension), the orbit complexes at each odd level `m` and at level one are isomorphic;
(c) if `dim Y_2 = 2` and `w` is neither `1` nor `-1` on `Y_2`, the orbit complex at every level `m ≥ 1` is pure and Cohen-Macaulay;
(d) if `dim Y_2 ≤ 2`, then for each odd `m` the orbit complex at level `m` is pure (Cohen-Macaulay) if and only if the one at level one is. -/
def P1ODD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)), A ⊆ roots cs → ∀ w : W,
      (∀ v ∈ R3EVEN.flat M A, F16.CoxeterSystem.geometricRepresentation cs w v ∈ R3EVEN.flat M A) → ∀ t : Bool,
        (Module.finrank ℝ (Y2 cs A w) ≤ 1 → ∀ m, 1 ≤ m → IsPure (R3EVEN.KG cs χ m (Gt χ m t) A w) ∧ IsCM (R3EVEN.KG cs χ m (Gt χ m t) A w)) ∧
        (((∀ y ∈ Y2 cs A w, F16.CoxeterSystem.geometricRepresentation cs w y = y) ∨ ∀ y ∈ Y2 cs A w, F16.CoxeterSystem.geometricRepresentation cs w y = -y) →
          ∀ m, Odd m → SimpIso (R3EVEN.KG cs χ 1 (Gt χ 1 t) A w) (R3EVEN.KG cs χ m (Gt χ m t) A w)) ∧
        (Module.finrank ℝ (Y2 cs A w) = 2 → (∃ y ∈ Y2 cs A w, F16.CoxeterSystem.geometricRepresentation cs w y ≠ y) →
          (∃ y ∈ Y2 cs A w, F16.CoxeterSystem.geometricRepresentation cs w y ≠ -y) →
          ∀ m, 1 ≤ m → IsPure (R3EVEN.KG cs χ m (Gt χ m t) A w) ∧ IsCM (R3EVEN.KG cs χ m (Gt χ m t) A w)) ∧
        (Module.finrank ℝ (Y2 cs A w) ≤ 2 → ∀ m, Odd m →
          (IsPure (R3EVEN.KG cs χ m (Gt χ m t) A w) ↔ IsPure (R3EVEN.KG cs χ 1 (Gt χ 1 t) A w)) ∧
          (IsCM (R3EVEN.KG cs χ m (Gt χ m t) A w) ↔ IsCM (R3EVEN.KG cs χ 1 (Gt χ 1 t) A w)))

theorem pure_iso {P P' : Type} [LinearOrder P] [LinearOrder P'] {X : Finset (Finset P)} {X' : Finset (Finset P')} (h : SimpIso X X') : IsPure X → IsPure X' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  -- faces correspond through `e`, with their inclusions and their sizes
  let φ : Finset (verts X) → Finset P := fun s => s.map (Function.Embedding.subtype _)
  let φ' : Finset (verts X') → Finset P' := fun s => s.map (Function.Embedding.subtype _)
  have back : ∀ s' ∈ X', ∃ s : Finset (verts X), φ s ∈ X ∧ φ' (s.map e.toEmbedding) = s' := by
    intro s' hs'
    let u : Finset (verts X') := s'.subtype (· ∈ verts X')
    have hu : φ' u = s' := by
      ext x; simp only [φ', u, Finset.mem_map, Finset.mem_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨⟨x, h2 s' hs' hx⟩, hx, rfl⟩
    have hu' : (u.map e.symm.toEmbedding).map e.toEmbedding = u := by
      rw [Finset.map_map]; convert Finset.map_refl using 2; ext x; simp
    refine ⟨u.map e.symm.toEmbedding, (h3 _).2 ?_, ?_⟩
    · change φ' _ ∈ X'; rw [hu', hu]; exact hs'
    · rw [hu', hu]
  have forth : ∀ s ∈ X, ∃ u : Finset (verts X), φ u = s := by
    intro s hs
    refine ⟨s.subtype (· ∈ verts X), ?_⟩
    ext x; simp only [φ, Finset.mem_map, Finset.mem_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, h1 s hs hx⟩, hx, rfl⟩
  have card : ∀ u : Finset (verts X), (φ' (u.map e.toEmbedding)).card = (φ u).card := fun u => by simp [φ, φ']
  have hd : dim X = dim X' := by
    unfold dim
    congr 2
    apply le_antisymm
    · refine Finset.sup_le fun s hs => ?_
      obtain ⟨u, rfl⟩ := forth s hs
      rw [← card u]; exact Finset.le_sup (f := Finset.card) ((h3 u).1 hs)
    · refine Finset.sup_le fun s' hs' => ?_
      obtain ⟨u, hu, rfl⟩ := back s' hs'
      rw [card u]; exact Finset.le_sup (f := Finset.card) hu
  intro hp s' hs'
  obtain ⟨hsX, hmax⟩ := Finset.mem_filter.1 hs'
  obtain ⟨u, hu, rfl⟩ := back s' hsX
  rw [card u, ← hd]
  refine hp _ (Finset.mem_filter.2 ⟨hu, fun s hs hle => ?_⟩)
  obtain ⟨u', rfl⟩ := forth s hs
  have h4 : u ⊆ u' := Finset.map_subset_map.1 hle
  have h5 := hmax _ ((h3 u').1 hs) (Finset.map_subset_map.2 (Finset.map_subset_map.2 h4))
  have h6 : u = u' := Finset.map_injective _ (Finset.map_injective _ h5)
  rw [h6]

theorem core (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (hirr : IsIrreducible Q.M) (A : Set (Q.B →₀ ℝ)) (w : Q.G)
    (hw : ∀ y ∈ R3EVEN.flat Q.M A, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ R3EVEN.flat Q.M A) (t : Bool) :
    (Module.finrank ℝ (Y2 Q.cs A w) ≤ 1 → ∀ m, 1 ≤ m → IsPure (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) ∧ IsCM (R3EVEN.KG Q.cs χ m (Gt χ m t) A w)) ∧
        (((∀ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y = y) ∨ ∀ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y = -y) →
          ∀ m, Odd m → SimpIso (R3EVEN.KG Q.cs χ 1 (Gt χ 1 t) A w) (R3EVEN.KG Q.cs χ m (Gt χ m t) A w)) ∧
        (Module.finrank ℝ (Y2 Q.cs A w) = 2 → (∃ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y ≠ y) →
          (∃ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y ≠ -y) →
          ∀ m, 1 ≤ m → IsPure (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) ∧ IsCM (R3EVEN.KG Q.cs χ m (Gt χ m t) A w)) ∧
        (Module.finrank ℝ (Y2 Q.cs A w) ≤ 2 → ∀ m, Odd m →
          (IsPure (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) ↔ IsPure (R3EVEN.KG Q.cs χ 1 (Gt χ 1 t) A w)) ∧
          (IsCM (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) ↔ IsCM (R3EVEN.KG Q.cs χ 1 (Gt χ 1 t) A w))) := by
  have pc : ∀ {X : Finset (Finset (AtomOf (FUSS.FussVtx Q.B)))}, IsCM X → IsPure X ∧ IsCM X := fun h => ⟨F31.PureGlue.isPure_of_isCM _ h, h⟩
  have hb : ((∀ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y = y) ∨ ∀ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y = -y) →
      ∀ m, Odd m → SimpIso (R3EVEN.KG Q.cs χ 1 (Gt χ 1 t) A w) (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) := by
    rintro h m ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨Equiv.refl _, fun s hs => F18.JoinApi.face_subset_verts_aux _ (orbitC_isComplex _ _ (Yf_cx Q hχ le_rfl A)) s hs,
        fun s hs => F18.JoinApi.face_subset_verts_aux _ (orbitC_isComplex _ _ (Yf_cx Q hχ le_rfl A)) s hs, fun s => by simp⟩
    · exact level_iso Q hχ hk t w A (fix_of_sign Q hχ (by omega) t w A h)
  refine ⟨fun h m hm => pc (part_a Q hχ hm t w A h), hb, fun h e1 e2 m hm => pc (part_c Q hχ hirr hm t w A h hw e1 e2), fun h m ho => ?_⟩
  have hm : 1 ≤ m := ho.pos
  by_cases h1 : (∀ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y = y) ∨ ∀ y ∈ Y2 Q.cs A w, F16.CoxeterSystem.geometricRepresentation Q.cs w y = -y
  · have hi := hb h1 m ho
    exact ⟨⟨pure_iso (F16.Glue.simpIso_symm _ _ hi), pure_iso hi⟩, (F16.Glue.simpIso_isCM _ _ hi).symm⟩
  · have hboth : ∀ m, 1 ≤ m → IsPure (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) ∧ IsCM (R3EVEN.KG Q.cs χ m (Gt χ m t) A w) := by
      intro m hm
      rcases Nat.lt_or_ge (Module.finrank ℝ (Y2 Q.cs A w)) 2 with h2 | h2
      · exact pc (part_a Q hχ hm t w A (by omega))
      · push Not at h1
        exact pc (part_c Q hχ hirr hm t w A (le_antisymm h h2) hw h1.1 h1.2)
    exact ⟨iff_of_true (hboth m hm).1 (hboth 1 le_rfl).1, iff_of_true (hboth m hm).2 (hboth 1 le_rfl).2⟩

theorem unitProof_P1ODD : P1ODD := by
  intro B W _ _ M _ _ cs hirr χ A _ w hw t
  convert core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hirr A w hw t

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section NC
variable (Q : CoxFactor)

local notation "Vs" => Q.B →₀ ℝ

theorem bfs (x a b : Vs) : bf Q x (a - b) = bf Q x a - bf Q x b := by unfold bf; rw [map_sub]
theorem sbf (a b x : Vs) : bf Q (a - b) x = bf Q a x - bf Q b x := by rw [bf_comm, bfs, bf_comm Q x a, bf_comm Q x b]
theorem abf (a b x : Vs) : bf Q (a + b) x = bf Q a x + bf Q b x := by rw [bf_comm, bf_add, bf_comm Q x a, bf_comm Q x b]
theorem bf0 (x : Vs) : bf Q x 0 = 0 := by unfold bf; rw [map_zero]
theorem zbf (x : Vs) : bf Q 0 x = 0 := by rw [bf_comm, bf0]

/-- the Coxeter element `c_K c_J` -/
noncomputable def gm : Q.G := Q.chi.prod true * Q.chi.prod false

noncomputable def pre (a : Vs) : Vs := L Q true (col Q true a)

theorem E_pre (a b : Vs) : E Q true a b = bf Q (pre Q a) b := by
  unfold E pre; rw [← bf_col, L_symm, bf_comm]

theorem E_right (a b : Vs) : E Q true a b = bf Q (col Q true (L Q true b)) a := by
  unfold E; rw [bf_comm]

theorem col_pre (a : Vs) : col Q false (pre Q a) = -L Q true a := by
  unfold pre
  have h := L_col Q false a
  rw [show (!false) = true from rfl] at h
  rw [h, col_col]
  have h2 := L_not Q true a
  rwa [show (!true) = false from rfl] at h2

theorem gm_apply (x : Vs) : grp Q (gm Q) x = col Q true (col Q false x) := grp_mul Q _ _ x

theorem pre_gm (a : Vs) : pre Q a - grp Q (gm Q) (pre Q a) = a := by
  rw [gm_apply, col_pre, map_neg, sub_neg_eq_add]
  refine bf_ext Q fun i => ?_
  rw [bf_add, ← E_add Q true a (simpleRoot i) |>.trans (bf_comm Q _ _), E_pre, E_right, bf_comm Q (simpleRoot i) (pre Q a), bf_comm Q (simpleRoot i) _]

theorem gm_inj {x : Vs} (h : grp Q (gm Q) x = x) : x = 0 := by
  let f : Vs →ₗ[ℝ] Vs := LinearMap.id - grp Q (gm Q)
  have hs : Function.Surjective f := fun a => ⟨pre Q a, pre_gm Q a⟩
  have hi : Function.Injective f := LinearMap.injective_iff_surjective.2 hs
  exact hi (by change x - grp Q (gm Q) x = 0 - grp Q (gm Q) 0; rw [h, map_zero]; simp)

theorem gm_uniq {x a : Vs} (h : x - grp Q (gm Q) x = a) : x = pre Q a := by
  have h2 := pre_gm Q a
  have h3 : grp Q (gm Q) (x - pre Q a) = x - pre Q a := by
    rw [map_sub]
    have e1 : grp Q (gm Q) x = x - a := by rw [← h]; abel
    have e2 : grp Q (gm Q) (pre Q a) = pre Q a - a := by nth_rewrite 3 [← h2]; abel
    rw [e1, e2]; abel
  exact sub_eq_zero.1 (gm_inj Q h3)

/-- `U` is the moved space of `v`, and the form `E` of the Coxeter element is that of `v` on `U` -/
structure NCs (U : Submodule ℝ Vs) (v : Q.G) : Prop where
  perp : ∀ y, y ∈ U ↔ ∀ x, grp Q v x = x → bf Q x y = 0
  inv : ∀ y ∈ U, ∃ y1, y1 - grp Q v y1 = y ∧ ∀ z ∈ U, E Q true y z = bf Q y1 z

/-- `U` is cut out by conditions `E(a, y) = 0`, `a` a root -/
def WS (U : Submodule ℝ Vs) : Prop := ∃ D : Set Vs, (∀ a ∈ D, a ∈ roots Q.cs) ∧ ∀ y, y ∈ U ↔ ∀ a ∈ D, E Q true a y = 0

def Nc (U : Submodule ℝ Vs) : Prop := (∃ v, NCs Q U v) ∧ WS Q U

theorem refl_app {a : Vs} (ha : a ∈ roots Q.cs) (x : Vs) : grp Q (rootRefl Q.cs a) x = x - (2 * bf Q a x) • a := F44.Vert.rootRefl_apply Q.cs ha x

theorem root_one {a : Vs} (ha : a ∈ roots Q.cs) : bf Q a a = 1 := S9NC.form_root Q.cs ha

theorem half {v : Q.G} {a a1 : Vs} (ha : a ∈ roots Q.cs) (h : a1 - grp Q v a1 = a) : bf Q a a1 = 1 / 2 := by
  have h1 : grp Q v a1 = a1 - a := by rw [← h]; abel
  have h2 := bf_grp Q v a1 a1
  rw [h1] at h2
  have h3 := root_one Q ha
  have h4 := bf_comm Q a1 a
  simp only [bfs, sbf] at h2
  linarith

/-- the subspace `{y ∈ U : E(a, y) = 0}` -/
noncomputable def cutL (U : Submodule ℝ Vs) (a : Vs) : Submodule ℝ Vs := U ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M (pre Q a))

/-- the subspace `{y ∈ U : E(y, b) = 0}` -/
noncomputable def cutR (U : Submodule ℝ Vs) (b : Vs) : Submodule ℝ Vs := U ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M (col Q true (L Q true b)))

theorem mem_cutL {U : Submodule ℝ Vs} {a y : Vs} : y ∈ cutL Q U a ↔ y ∈ U ∧ E Q true a y = 0 := by
  unfold cutL; rw [Submodule.mem_inf, LinearMap.mem_ker, E_pre]; rfl

theorem mem_cutR {U : Submodule ℝ Vs} {b y : Vs} : y ∈ cutR Q U b ↔ y ∈ U ∧ E Q true y b = 0 := by
  unfold cutR; rw [Submodule.mem_inf, LinearMap.mem_ker, E_right]; rfl

theorem ncs_left {U : Submodule ℝ Vs} {v : Q.G} (h : NCs Q U v) {a : Vs} (ha : a ∈ roots Q.cs) (haU : a ∈ U) : NCs Q (cutL Q U a) (rootRefl Q.cs a * v) := by
  obtain ⟨a1, h1, h2⟩ := h.inv a haU
  have hh := half Q ha h1
  have h3 := root_one Q ha
  have hv1 : grp Q v a1 = a1 - a := by rw [← h1]; abel
  have hf : grp Q (rootRefl Q.cs a * v) a1 = a1 := by
    rw [grp_mul, hv1, refl_app Q ha, bfs, hh, h3]; module
  refine ⟨fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨hyU, hya⟩ := (mem_cutL Q).1 hy
    rw [h2 y hyU] at hya
    have h4 : grp Q v x = x - (2 * bf Q a x) • a := by
      have h5 := congrArg (grp Q (rootRefl Q.cs a)) hx
      rw [grp_mul, refl_app Q ha (grp Q _ _), refl_app Q ha x] at h5
      have h6 : bf Q a (grp Q v x) = -bf Q a x := by
        have h7 := congrArg (bf Q a) hx
        rw [grp_mul, refl_app Q ha, bfs, bf_smul, h3] at h7
        linarith
      rw [grp_mul, refl_app Q ha, h6] at hx
      rw [eq_comm, ← sub_eq_iff_eq_add'.symm.trans eq_comm] at hx
      rw [hx]; module
    have h5 : grp Q v (x - (2 * bf Q a x) • a1) = x - (2 * bf Q a x) • a1 := by
      rw [map_sub, map_smul, h4, hv1]; module
    have h6 := (h.perp y).1 hyU _ h5
    rw [sbf, smul_bf, hya, mul_zero, sub_zero] at h6
    exact h6
  · have hyU : y ∈ U := (h.perp y).2 fun x hx => hy x (by
      have h4 := (h.perp a).1 haU x hx
      rw [grp_mul, hx, refl_app Q ha, bf_comm, h4]; simp)
    exact (mem_cutL Q).2 ⟨hyU, by rw [h2 y hyU]; exact hy _ hf⟩
  · obtain ⟨hyU, hya⟩ := (mem_cutL Q).1 hy
    obtain ⟨y1, h4, h5⟩ := h.inv y hyU
    refine ⟨y1, ?_, fun z hz => h5 z ((mem_cutL Q).1 hz).1⟩
    have h6 := E_add Q true a y
    rw [hya, h5 a haU, zero_add] at h6
    have h7 : grp Q v y1 = y1 - y := by rw [← h4]; abel
    rw [grp_mul, h7, refl_app Q ha, bfs, ← h6, bf_comm Q y1 a]
    simp

theorem ncs_right {U : Submodule ℝ Vs} {v : Q.G} (h : NCs Q U v) {b : Vs} (hb : b ∈ roots Q.cs) (hbU : b ∈ U) : NCs Q (cutR Q U b) (v * rootRefl Q.cs b) := by
  obtain ⟨b1, h1, h2⟩ := h.inv b hbU
  have hh := half Q hb h1
  have h3 := root_one Q hb
  have hv1 : grp Q v b1 = b1 - b := by rw [← h1]; abel
  have hf : grp Q (v * rootRefl Q.cs b) (b1 - b) = b1 - b := by
    rw [grp_mul, refl_app Q hb, bfs, hh, h3, ← hv1]
    congr 1
    rw [hv1]; module
  have hE : ∀ y ∈ U, E Q true y b = -bf Q (b1 - b) y := fun y hy => by
    have h4 := E_add Q true b y
    rw [h2 y hy] at h4
    rw [sbf]; linarith
  refine ⟨fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨hyU, hya⟩ := (mem_cutR Q).1 hy
    rw [hE y hyU, neg_eq_zero] at hya
    have h5 : grp Q v (x + (2 * bf Q b x) • (b1 - b)) = x + (2 * bf Q b x) • (b1 - b) := by
      rw [grp_mul, refl_app Q hb] at hx
      have h6 : x + (2 * bf Q b x) • (b1 - b) = (x - (2 * bf Q b x) • b) + (2 * bf Q b x) • b1 := by module
      nth_rewrite 1 [h6]
      rw [map_add, hx, map_smul, hv1]
    have h6 := (h.perp y).1 hyU _ h5
    rw [abf, smul_bf, hya, mul_zero, _root_.add_zero] at h6
    exact h6
  · have hyU : y ∈ U := (h.perp y).2 fun x hx => hy x (by
      have h4 := (h.perp b).1 hbU x hx
      rw [grp_mul, refl_app Q hb, bf_comm, h4]; simp [hx])
    exact (mem_cutR Q).2 ⟨hyU, by rw [hE y hyU, hy _ hf, neg_zero]⟩
  · obtain ⟨hyU, hya⟩ := (mem_cutR Q).1 hy
    obtain ⟨y1, h4, h5⟩ := h.inv y hyU
    refine ⟨y1, ?_, fun z hz => h5 z ((mem_cutR Q).1 hz).1⟩
    rw [h5 b hbU, bf_comm] at hya
    rw [grp_mul, refl_app Q hb, hya]
    simpa using h4

theorem nc_left {U : Submodule ℝ Vs} (h : Nc Q U) {a : Vs} (ha : a ∈ roots Q.cs) (haU : a ∈ U) : Nc Q (cutL Q U a) := by
  obtain ⟨⟨v, hv⟩, D, hD, hU⟩ := h
  refine ⟨⟨_, ncs_left Q hv ha haU⟩, insert a D, fun x hx => ?_, fun y => ?_⟩
  · rcases hx with rfl | hx
    · exact ha
    · exact hD x hx
  · rw [mem_cutL, hU]; simp [and_comm]

theorem nc_right {U : Submodule ℝ Vs} (h : Nc Q U) {b : Vs} (hb : b ∈ roots Q.cs) (hbU : b ∈ U) : Nc Q (cutR Q U b) := by
  obtain ⟨⟨v, hv⟩, D, hD, hU⟩ := h
  refine ⟨⟨_, ncs_right Q hv hb hbU⟩, insert (gam Q true b) D, fun x hx => ?_, fun y => ?_⟩
  · rcases hx with rfl | hx
    · exact root_grp Q _ (root_grp Q _ hb)
    · exact hD x hx
  · rw [mem_cutR, hU]; simp [and_comm, E_gam]

theorem nc_top : NCs Q ⊤ (gm Q) := by
  refine ⟨fun y => ⟨fun _ x hx => ?_, fun _ => trivial⟩, fun y _ => ⟨pre Q y, pre_gm Q y, fun z _ => E_pre Q y z⟩⟩
  rw [gm_inj Q hx, zbf]

/-- each functional is a product with a vector -/
theorem riesz (f : Vs →ₗ[ℝ] ℝ) : ∃ x, ∀ z, bf Q z x = f z := by
  refine ⟨∑ j, (2 * f (simpleRoot j)) • om Q j, fun z => ?_⟩
  have hz : z = ∑ i, z i • simpleRoot i := by ext j; simp [simpleRoot]
  conv_rhs => rw [hz, map_sum]
  rw [bf_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bf_comm, bf_sum, map_smul, smul_eq_mul, Finset.sum_eq_single i]
  · rw [smul_bf, bf_comm, bf_om, if_pos rfl]; ring
  · intro j _ hj; rw [smul_bf, bf_comm, bf_om, if_neg hj.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- a moved space is spanned by its positive roots -/
theorem root_span {U : Submodule ℝ Vs} {v : Q.G} (h : NCs Q U v) {y : Vs} (hy : y ∈ U) : y ∈ Submodule.span ℝ {b | IsPosRoot Q b ∧ b ∈ U} := by
  by_contra hn
  obtain ⟨f, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨x, hx⟩ := riesz Q f
  have h3 : grp Q v x = x := by
    refine (S9NC.mf Q.cs v x).1 (S9NC.fix_of_orth Q.cs v x fun γ hγ => ?_)
    have h4 : γ ∈ U := (h.perp γ).2 fun z hz => by rw [bf_comm]; exact hγ.2 z ((S9NC.mf Q.cs v z).2 hz)
    have h5 := h2 (Submodule.subset_span ⟨hγ.1, h4⟩)
    rw [LinearMap.mem_ker, ← hx] at h5
    exact h5
  have h4 := (h.perp y).1 hy x h3
  rw [bf_comm, hx] at h4
  exact h1 h4

theorem lamP_eq (b : Vs) : E1.lamP Q.chi true b = -L Q true b := by
  have h1 : F16.xv Q.chi b = pre Q b := gm_uniq Q (S9NC.x_sub Q.cs Q.chi b)
  have h2 := S9NC.x_lam Q.cs Q.chi b
  rw [h1] at h2
  have h3 : col Q false (pre Q b) = E1.lamP Q.chi true b := by
    rw [h2]; exact col_col Q false _
  rw [← h3, col_pre]

end NC

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section NC2
variable (Q : CoxFactor)

local notation "Vs" => Q.B →₀ ℝ
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

theorem mem_mov {v : Q.G} {y : Vs} : y ∈ PRINTBR.movSp Q.cs v ↔ ∃ x, x - grp Q v x = y := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    rw [map_neg]
    change _ = grp Q v x - x
    abel
  · rintro ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    change grp Q v (-x) - (-x) = _
    rw [map_neg]; abel

theorem mov_perp (v : Q.G) (y : Vs) : y ∈ PRINTBR.movSp Q.cs v ↔ ∀ x, grp Q v x = x → bf Q x y = 0 := by
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := (mem_mov Q).1 h
    have h1 := bf_grp Q v x z
    rw [hx] at h1
    rw [bfs, h1, sub_self]
  · intro h
    by_contra hn
    obtain ⟨f, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨x, hx⟩ := riesz Q f
    have h3 : grp Q v x = x := by
      have h4 : ∀ z, bf Q z (grp Q v x) = bf Q z x := fun z => by
        have h5 : bf Q (z - grp Q v z) (grp Q v x) = 0 := by
          have h6 : grp Q v (x - grp Q v x) = grp Q v x - grp Q v (grp Q v x) := map_sub _ _ _
          have h7 := h2 ((mem_mov Q).2 ⟨grp Q v⁻¹ z, rfl⟩)
          rw [LinearMap.mem_ker, ← hx] at h7
          have h8 : grp Q v (grp Q v⁻¹ z) = z := by rw [← grp_mul, mul_inv_cancel]; exact HXPRINTBR.sg_one Q.cs z
          rw [h8, sbf] at h7
          have h9 := bf_grp Q v (grp Q v⁻¹ z) x
          rw [h8] at h9
          rw [sbf, bf_grp]
          linarith
        rw [sbf, bf_grp] at h5; linarith
      exact bf_ext Q fun i => h4 _
    have := h x h3
    rw [bf_comm, hx] at this
    exact h1 this

theorem fin_gm : Module.finrank ℝ (PRINTBR.movSp Q.cs (gm Q)) = Fintype.card Q.B := by
  have h := HXPRINTBR.fin_mov Q.cs (gm Q)
  have h2 : PRINTBR.fixSp Q.cs (gm Q) = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    exact gm_inj Q (HXPRINTBR.mem_fix.1 hx)
  rw [h2, finrank_bot] at h
  exact h

theorem car (v : Q.G) : PRINTBR.reflLen Q.cs v = Module.finrank ℝ (PRINTBR.movSp Q.cs v) := CARTER.unitProof_CARTER.1 _ _ _ Q.cs v

/-- two factors of the Coxeter element with additive lengths have moved spaces with intersection `0` -/
theorem mov_dis {a b : Q.G} (hab : a * b = gm Q) (hl : PRINTBR.reflLen Q.cs a + PRINTBR.reflLen Q.cs b = PRINTBR.reflLen Q.cs (gm Q)) {y : Vs}
    (h1 : y ∈ PRINTBR.movSp Q.cs a) (h2 : y ∈ PRINTBR.movSp Q.cs b) : y = 0 := by
  rw [car, car, car, fin_gm] at hl
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (PRINTBR.movSp Q.cs a) (PRINTBR.movSp Q.cs b)
  have h4 := Submodule.finrank_mono (HXPRINTBR.mov_mul Q.cs a b)
  rw [hab, fin_gm] at h4
  have h5 : Module.finrank ℝ (PRINTBR.movSp Q.cs a ⊓ PRINTBR.movSp Q.cs b : Submodule ℝ Vs) = 0 := by omega
  have h6 := Submodule.finrank_eq_zero.1 h5
  have h7 : y ∈ (PRINTBR.movSp Q.cs a ⊓ PRINTBR.movSp Q.cs b : Submodule ℝ Vs) := ⟨h1, h2⟩
  rw [h6] at h7
  exact h7

theorem split {a b : Q.G} (hab : a * b = gm Q) (hl : PRINTBR.reflLen Q.cs a + PRINTBR.reflLen Q.cs b = PRINTBR.reflLen Q.cs (gm Q)) {x y1 : Vs}
    (h : x - grp Q (gm Q) x = y1 - grp Q a y1) : grp Q b x = x ∧ grp Q a (x - y1) = x - y1 := by
  have h1 : grp Q (gm Q) x = grp Q a (grp Q b x) := by rw [← hab, grp_mul]
  have h2 : grp Q a (x - grp Q b x) = grp Q a (x - y1) - (x - y1) := by
    rw [h1] at h
    have h' : grp Q a (grp Q b x) = x - (y1 - grp Q a y1) := by rw [← h, sub_sub_cancel]
    rw [map_sub, map_sub, h']; abel
  have hinv : ∀ z, grp Q a⁻¹ (grp Q a z) = z := HXPRINTBR.sg_inv_sg Q.cs a
  have hinv' : ∀ z, grp Q a (grp Q a⁻¹ z) = z := HXPRINTBR.sg_sg_inv Q.cs a
  have h3 : x - grp Q b x = (-(grp Q a⁻¹ (x - y1))) - grp Q a (-(grp Q a⁻¹ (x - y1))) := by
    rw [← hinv (x - grp Q b x), h2, map_sub, hinv, map_neg, hinv']; abel
  have h4 := mov_dis Q hab hl ((mem_mov Q).2 ⟨_, h3.symm⟩) ((mem_mov Q).2 ⟨x, rfl⟩)
  refine ⟨(sub_eq_zero.1 h4).symm, ?_⟩
  rw [h4, map_zero] at h2
  exact sub_eq_zero.1 h2.symm

/-- the moved space of an element below the Coxeter element -/
theorem nc_mov {u : Q.G} (h : PRINTBR.absOrd Q.cs u (gm Q)) : Nc Q (PRINTBR.movSp Q.cs u) := by
  have hl : PRINTBR.reflLen Q.cs (gm Q * u⁻¹) + PRINTBR.reflLen Q.cs u = PRINTBR.reflLen Q.cs (gm Q) := by
    have h1 := HXPRINTBR.reflLen_conj Q.cs u (u⁻¹ * gm Q)
    rw [show u * (u⁻¹ * gm Q) * u⁻¹ = gm Q * u⁻¹ by group] at h1
    rw [h1, add_comm]; exact h
  have hab : gm Q * u⁻¹ * u = gm Q := by group
  refine ⟨⟨u, mov_perp Q u, fun y hy => ?_⟩, {a | IsPosRoot Q a ∧ a ∈ PRINTBR.movSp Q.cs (gm Q * u⁻¹)}, fun a ha => ha.1.1, fun y => ?_⟩
  · obtain ⟨y1, h1⟩ := (mem_mov Q).1 hy
    refine ⟨y1, h1, fun z hz => ?_⟩
    have h2 := (split Q (a := u) (b := u⁻¹ * gm Q) (by group) h (x := pre Q y) (y1 := y1) (by rw [pre_gm, h1])).2
    have h3 := (mov_perp Q u z).1 hz _ h2
    rw [sbf] at h3
    rw [E_pre]; linarith
  · rw [mov_perp]
    constructor
    · rintro h1 a ⟨-, ha⟩
      obtain ⟨a1, h2⟩ := (mem_mov Q).1 ha
      rw [E_pre]
      exact h1 _ (split Q hab hl (x := pre Q a) (y1 := a1) (by rw [pre_gm, h2])).1
    · intro h1 x hx
      have h2 : x - grp Q (gm Q) x ∈ PRINTBR.movSp Q.cs (gm Q * u⁻¹) := (mem_mov Q).2 ⟨x, by
        conv_rhs => rw [← hab, grp_mul, hx]⟩
      rw [gm_uniq Q (x := x) rfl, ← E_pre]
      have hn : NCs Q (PRINTBR.movSp Q.cs (gm Q * u⁻¹)) (gm Q * u⁻¹) := by
        refine ⟨mov_perp Q _, fun z hz => ?_⟩
        obtain ⟨z1, h3⟩ := (mem_mov Q).1 hz
        refine ⟨z1, h3, fun t ht => ?_⟩
        have h4 := (split Q hab hl (x := pre Q z) (y1 := z1) (by rw [pre_gm, h3])).2
        have h5 := (mov_perp Q _ t).1 ht _ h4
        rw [sbf] at h5
        rw [E_pre]; linarith
      have h3 := root_span Q hn h2
      have h4 : Submodule.span ℝ {b | IsPosRoot Q b ∧ b ∈ PRINTBR.movSp Q.cs (gm Q * u⁻¹)} ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M (col Q true (L Q true y))) := by
        refine Submodule.span_le.2 fun b hb => ?_
        have := h1 b hb
        rw [E_right] at this
        exact this
      have h5 := h4 h3
      rw [E_right]
      exact h5

theorem Ea (a x y : Vs) : E Q true a (x + y) = E Q true a x + E Q true a y := by rw [E_pre, E_pre, E_pre, bf_add]
theorem Es (a : Vs) (c : ℝ) (x : Vs) : E Q true a (c • x) = c * E Q true a x := by rw [E_pre, E_pre, bf_smul]
theorem aE (a x y : Vs) : E Q true (x + y) a = E Q true x a + E Q true y a := by rw [E_right, E_right, E_right, bf_add]
theorem sE (a : Vs) (c : ℝ) (x : Vs) : E Q true (c • x) a = c * E Q true x a := by rw [E_right, E_right, bf_smul]
theorem E0 (a : Vs) : E Q true a 0 = 0 := by rw [E_pre, bf0]
theorem oE (a : Vs) : E Q true 0 a = 0 := by rw [E_right, bf0]
theorem Eself {a : Vs} (ha : a ∈ roots Q.cs) : E Q true a a = 1 / 2 := by
  have h := E_add Q true a a
  rw [root_one Q ha] at h; linarith

/-- the cut `{y ∈ U : E(x, y) = 0 for x ∈ D}` -/
def Cu (U : Submodule ℝ Vs) (D : Finset Lb) : Submodule ℝ Vs where
  carrier := {y | y ∈ U ∧ ∀ x ∈ D, E Q true x.1 y = 0}
  add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1, fun x hx => by rw [Ea, ha.2 x hx, hb.2 x hx, _root_.add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun x _ => E0 Q _⟩
  smul_mem' := fun c y hy => ⟨U.smul_mem c hy.1, fun x hx => by rw [Es, hy.2 x hx, mul_zero]⟩

/-- the cut `{y ∈ U : E(y, x) = 0 for x ∈ D}` -/
def Cv (U : Submodule ℝ Vs) (D : Finset Lb) : Submodule ℝ Vs where
  carrier := {y | y ∈ U ∧ ∀ x ∈ D, E Q true y x.1 = 0}
  add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1, fun x hx => by rw [aE, ha.2 x hx, hb.2 x hx, _root_.add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun x _ => oE Q _⟩
  smul_mem' := fun c y hy => ⟨U.smul_mem c hy.1, fun x hx => by rw [sE, hy.2 x hx, mul_zero]⟩

theorem mem_Cu {U : Submodule ℝ Vs} {D : Finset Lb} {y : Vs} : y ∈ Cu Q U D ↔ y ∈ U ∧ ∀ x ∈ D, E Q true x.1 y = 0 := Iff.rfl
theorem mem_Cv {U : Submodule ℝ Vs} {D : Finset Lb} {y : Vs} : y ∈ Cv Q U D ↔ y ∈ U ∧ ∀ x ∈ D, E Q true y x.1 = 0 := Iff.rfl

/-- `E` vanishes from the earlier label to the later one -/
def Ord (D : Finset Lb) : Prop := ∀ x ∈ D, ∀ y ∈ D, x ≠ y → P1MK.pos Q true x ≤ P1MK.pos Q true y → E Q true x.1 y.1 = 0

theorem ord_mono {D D' : Finset Lb} (h : Ord Q D) (hs : D' ⊆ D) : Ord Q D' := fun x hx y hy => h x (hs hx) y (hs hy)

theorem Cu_insert (U : Submodule ℝ Vs) (D : Finset Lb) (a : Lb) : Cu Q U (insert a D) = cutL Q (Cu Q U D) a.1 := by
  ext y; rw [mem_cutL, mem_Cu, mem_Cu, Finset.forall_mem_insert]; tauto

theorem Cv_insert (U : Submodule ℝ Vs) (D : Finset Lb) (a : Lb) : Cv Q U (insert a D) = cutR Q (Cv Q U D) a.1 := by
  ext y; rw [mem_cutR, mem_Cv, mem_Cv, Finset.forall_mem_insert]; tauto

theorem Cu_empty (U : Submodule ℝ Vs) : Cu Q U ∅ = U := by ext y; rw [mem_Cu]; simp
theorem Cv_empty (U : Submodule ℝ Vs) : Cv Q U ∅ = U := by ext y; rw [mem_Cv]; simp

theorem nc_Cu {U : Submodule ℝ Vs} (hU : Nc Q U) (D : Finset Lb) (hD : ∀ x ∈ D, x.1 ∈ roots Q.cs ∧ x.1 ∈ U) (ho : Ord Q D) : Nc Q (Cu Q U D) := by
  induction D using Finset.induction_on_max_value (P1MK.pos Q true) with
  | empty => rwa [Cu_empty]
  | insert a s ha hm ih =>
    rw [Cu_insert]
    have h1 := hD a (Finset.mem_insert_self a s)
    refine nc_left Q (ih (fun x hx => hD x (Finset.mem_insert_of_mem hx)) (ord_mono Q ho (Finset.subset_insert a s))) h1.1 ⟨h1.2, fun x hx => ?_⟩
    exact ho x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (fun h => ha (h ▸ hx)) (hm x hx)

theorem nc_Cv {U : Submodule ℝ Vs} (hU : Nc Q U) (D : Finset Lb) (hD : ∀ x ∈ D, x.1 ∈ roots Q.cs ∧ x.1 ∈ U) (ho : Ord Q D) : Nc Q (Cv Q U D) := by
  induction D using Finset.induction_on_min_value (P1MK.pos Q true) with
  | empty => rwa [Cv_empty]
  | insert a s ha hm ih =>
    rw [Cv_insert]
    have h1 := hD a (Finset.mem_insert_self a s)
    refine nc_right Q (ih (fun x hx => hD x (Finset.mem_insert_of_mem hx)) (ord_mono Q ho (Finset.subset_insert a s))) h1.1 ⟨h1.2, fun x hx => ?_⟩
    exact ho a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx)) (hm x hx)

/-- the span of the roots of a set of labels -/
noncomputable def Sp (D : Finset Lb) : Submodule ℝ Vs := Submodule.span ℝ {b | ∃ x ∈ D, b = x.1}

theorem below (D : Finset Lb) (hD : ∀ x ∈ D, x.1 ∈ roots Q.cs) (ho : Ord Q D) :
    ∃ u : Q.G, PRINTBR.movSp Q.cs u ≤ Sp Q D ∧ NCs Q (Cu Q ⊤ D) (u⁻¹ * gm Q) ∧ Module.finrank ℝ (Cu Q ⊤ D) + D.card ≤ Fintype.card Q.B := by
  induction D using Finset.induction_on_max_value (P1MK.pos Q true) with
  | empty =>
    refine ⟨1, by rw [HXPRINTBR.mov_one]; exact bot_le, ?_, ?_⟩
    · rw [Cu_empty, inv_one, one_mul]; exact nc_top Q
    · rw [Cu_empty, finrank_top, Module.finrank_finsupp_self]; simp
  | insert a s ha hm ih =>
    obtain ⟨u, h1, h2, h3⟩ := ih (fun x hx => hD x (Finset.mem_insert_of_mem hx)) (ord_mono Q ho (Finset.subset_insert a s))
    have h4 := hD a (Finset.mem_insert_self a s)
    have h5 : a.1 ∈ Cu Q ⊤ s := ⟨trivial, fun x hx =>
      ho x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (fun h => ha (h ▸ hx)) (hm x hx)⟩
    have hr : IsRootReflection Q.cs a.1 (rootRefl Q.cs a.1) := by
      obtain ⟨w, i, h⟩ := h4
      exact Classical.epsilon_spec (p := IsRootReflection Q.cs a.1) ⟨w * Q.cs.simple i * w⁻¹, w, i, h, rfl⟩
    refine ⟨u * rootRefl Q.cs a.1, ?_, ?_, ?_⟩
    · refine (HXPRINTBR.mov_mul Q.cs _ _).trans (sup_le (h1.trans ?_) ((HXPRINTBR.root_mov Q.cs hr).trans ?_))
      · exact Submodule.span_mono fun b ⟨x, hx, h⟩ => ⟨x, Finset.mem_insert_of_mem hx, h⟩
      · exact Submodule.span_mono fun b hb => ⟨a, Finset.mem_insert_self a s, hb⟩
    · rw [Cu_insert, _root_.mul_inv_rev, HXPRINTBR.rootRefl_inv Q.cs hr, mul_assoc]
      exact ncs_left Q h2 h4 h5
    · rw [Cu_insert, Finset.card_insert_of_notMem ha]
      have h6 : cutL Q (Cu Q ⊤ s) a.1 < Cu Q ⊤ s := by
        refine lt_of_le_of_ne inf_le_left fun h => ?_
        rw [← h, mem_cutL, Eself Q h4] at h5
        norm_num at h5
      have := Submodule.finrank_lt_finrank_of_lt h6
      omega

/-- **the span of the roots of a face is the moved space of an element below the Coxeter element** -/
theorem frame_mov (D : Finset Lb) (hD : ∀ x ∈ D, x.1 ∈ roots Q.cs) (ho : Ord Q D) :
    ∃ u : Q.G, PRINTBR.absOrd Q.cs u (gm Q) ∧ Sp Q D = PRINTBR.movSp Q.cs u ∧ Module.finrank ℝ (Sp Q D) = D.card := by
  obtain ⟨u, h1, h2, h3⟩ := below Q D hD ho
  have h4 : PRINTBR.movSp Q.cs (u⁻¹ * gm Q) = Cu Q ⊤ D := by ext y; rw [mov_perp, h2.perp]
  have h5 : Module.finrank ℝ (Sp Q D) ≤ D.card := by
    have : {b | ∃ x ∈ D, b = x.1} = ((D.image Prod.fst : Finset Vs) : Set Vs) := by ext b; simp [eq_comm]
    unfold Sp
    rw [this]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h6 := Submodule.finrank_mono h1
  have h7 := Submodule.finrank_mono (HXPRINTBR.mov_mul Q.cs u (u⁻¹ * gm Q))
  rw [mul_inv_cancel_left, fin_gm] at h7
  have h8 := Submodule.finrank_add_le_finrank_add_finrank (PRINTBR.movSp Q.cs u) (PRINTBR.movSp Q.cs (u⁻¹ * gm Q))
  rw [h4] at h7 h8
  refine ⟨u, ?_, (Submodule.eq_of_le_of_finrank_le h1 (by omega)).symm, by omega⟩
  unfold PRINTBR.absOrd
  rw [car, car, car, fin_gm, h4]; omega

/-- the positive labels of a face are ordered -/
theorem face_ord {m : ℕ} {f : Finset Lb} (hf : Face Q m true f) {D : Finset Lb} (hs : D ⊆ f) (hp : ∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2) : Ord Q D := by
  intro x hx y hy hne hle
  obtain ⟨h1, h2, h3⟩ := hf.2 x (hs hx) y (hs hy) hne
  obtain ⟨p1, p2⟩ := hp x hx
  obtain ⟨p3, p4⟩ := hp y hy
  obtain ⟨s1, s2, -⟩ := slc_spec Q p1 true
  obtain ⟨s3, s4, -⟩ := slc_spec Q p3 true
  unfold P1MK.pos at hle
  rw [if_neg (by omega), if_neg (by omega)] at hle
  rcases Nat.lt_trichotomy x.2 y.2 with h | h | h
  · exact h1 h
  · have h4 := (h3 h).1
    rw [h] at hle
    refine le_antisymm (HXLIFT.E_nonpos Q _ true x.1 y.1 p1 p3 (fun h5 => hne (Prod.ext h5 h)) rfl (show P1MK.slc Q true x.1 ≤ P1MK.slc Q true y.1 by omega)) h4
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t, x.2 - 1 = (y.2 - 1) + 1 + t := ⟨x.2 - 1 - y.2, by omega⟩
    rw [ht, _root_.add_mul, _root_.add_mul] at hle
    omega

end NC2

end ODDLEM

namespace ODDLEM

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Cone
variable (Q : CoxFactor)

local notation "Vs" => Q.B →₀ ℝ
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

/-- positive roots that are pairwise compatible at level one -/
def Gc (T : Finset Vs) : Prop := (∀ b ∈ T, IsPosRoot Q b) ∧ ∀ b ∈ T, ∀ b' ∈ T, b ≠ b' → 0 ≤ E Q true b b'

theorem gc_gamma {T : Finset Vs} (hp : ∀ b ∈ T, IsPosRoot Q b) : T ∈ F16.gammaC Q.chi ↔ Gc Q T := by
  classical
  have hinj : Function.Injective fun b : Vs => (b, 1) := fun a b h => congrArg Prod.fst h
  have h1 : T ∈ F16.gammaC Q.chi ↔ (T.image fun b => (b, 1)) ∈ FUSS.gammaM Q.chi 1 := by
    rw [P1MK.gamma_one, Finset.mem_image]
    constructor
    · intro h; exact ⟨T, h, rfl⟩
    · rintro ⟨g, hg, he⟩
      rwa [← Finset.image_injective hinj he]
  have hc : ∀ b ∈ T, Cod Q 1 (b, 1) (b, 1) := fun b hb => Or.inl ⟨hp b hb, le_rfl, le_rfl, rfl⟩
  have h2 : (T.image fun b => (b, 1)).image (code Q 1) = T.image fun b => (b, 1) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun b hb => cod_code Q 1 (hc b hb)
  rw [h1, P1MK.mem_gamma Q 1 le_rfl, h2]
  constructor
  · rintro ⟨-, h3, h4⟩
    refine ⟨hp, fun b hb b' hb' hne => ?_⟩
    exact ((h4 (b, 1) (Finset.mem_image_of_mem _ hb) (b', 1) (Finset.mem_image_of_mem _ hb') fun h => hne (congrArg Prod.fst h)).2.2 rfl).1
  · rintro ⟨-, h3⟩
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha a' ha' hne => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact (P1MK.mem_labels Q 1 le_rfl).2 (by rw [cod_code Q 1 (hc b hb)]; exact hc b hb)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact Or.inl ⟨hp b hb, le_rfl, le_rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 ha'
      have hne' : b ≠ b' := fun h => hne (by rw [h])
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ⟨h3 b hb b' hb' hne', h3 b' hb' b hb hne'.symm⟩⟩

theorem gc_uniq {T T' : Finset Vs} (h : Gc Q T) (h' : Gc Q T') (s s' : Vs → ℝ) (h0 : ∀ b ∈ T, 0 ≤ s b) (h0' : ∀ b ∈ T', 0 ≤ s' b)
    (he : ∑ b ∈ T, s b • b = ∑ b ∈ T', s' b • b) (b : Vs) : (if b ∈ T then s b else 0) = if b ∈ T' then s' b else 0 := by
  have key := S9NC.fan_uniq Q.cs Q.chi ((gc_gamma Q h.1).2 h) ((gc_gamma Q h'.1).2 h') (fun b => if b ∈ T then s b else 0) (fun b => if b ∈ T' then s' b else 0)
    (fun v => by split_ifs with hv; exacts [h0 v hv, le_rfl]) (fun v => by split_ifs with hv; exacts [h0' v hv, le_rfl])
    (fun v hv => if_neg hv) (fun v hv => if_neg hv) (by
      rw [Finset.sum_congr rfl fun b hb => by rw [if_pos hb], he]
      exact Finset.sum_congr rfl fun b hb => by rw [if_pos hb])
  exact congrFun key b

theorem gc_zero {T : Finset Vs} (h : Gc Q T) (t : Vs → ℝ) (he : ∑ b ∈ T, t b • b = 0) : ∀ b ∈ T, t b = 0 := by
  intro b hb
  have h1 := gc_uniq Q h h (fun b => max (t b) 0) (fun b => max (-t b) 0) (fun b _ => le_max_right _ _) (fun b _ => le_max_right _ _) (by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← he]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← sub_smul]
    congr 1
    rcases le_total (t b) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring) b
  rw [if_pos hb, if_pos hb] at h1
  rcases le_total (t b) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)] at h1; linarith
  · rw [max_eq_left h, max_eq_right (by linarith)] at h1; linarith

theorem E_lam (a y : Vs) : E Q true a y = -bf Q (col Q true a) (E1.lamP Q.chi true y) := by
  rw [lamP_eq, bf_neg, neg_neg, bf_col]; rfl

/-- **cones in a moved space**: a non-negative combination of positive roots of `U` lies in the open cone of a level one face of positive roots of `U` -/
theorem cone {U : Submodule ℝ Vs} (hU : WS Q U) {ι : Type} (S : Finset ι) (v : ι → Vs) (t : ι → ℝ) (hS : ∀ i ∈ S, IsPosRoot Q (v i) ∧ v i ∈ U) (ht : ∀ i ∈ S, 0 ≤ t i) :
    ∃ T, Gc Q T ∧ (∀ b ∈ T, b ∈ U) ∧ ∃ s : Vs → ℝ, (∀ b ∈ T, 0 < s b) ∧ ∑ i ∈ S, t i • v i = ∑ b ∈ T, s b • b := by
  classical
  obtain ⟨T, hT, s, hs, hy⟩ := S9NC.carrier Q.cs Q.chi (∑ i ∈ S, t i • v i)
  have hTp : ∀ b ∈ T, b ∈ positiveRoots Q.cs := S9NC.carrier_pos Q.cs Q.chi Q.irr hT hs (by
    rw [← hy]; intro i
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (ht j hj) ((hS j hj).1.2 i))
  refine ⟨T, (gc_gamma Q hTp).1 hT, ?_, s, hs, hy⟩
  obtain ⟨D, hD, hUD⟩ := hU
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have key : ∀ δ ∈ positiveRoots Q.cs, (∀ i ∈ S, bf Q δ (E1.lamP Q.chi true (v i)) = 0) → ∀ b ∈ T, bf Q δ (E1.lamP Q.chi true b) = 0 := by
    intro δ hδ h0 b hb
    have hcar : G4.IsCarrier χ' true (E1.lamP Q.chi true (∑ b ∈ T, s b • b)) T := ⟨hT, s, hs, S9NC.lam_sum Q.cs Q.chi T s⟩
    have hw := ((G4.unitProof_G4 Q.B Q.G Q.M Q.cs χ' true δ hδ).1 _ T hcar).2 (by
      have hone : ∀ i ∈ S, E1.lamP Q.chi true (v i) ∈ G2.Wall χ' true δ := by
        intro i hi
        refine G2.unitProof_G2 Q.B Q.G Q.M Q.cs χ' true δ (v i) hδ ((F16.mem_aPos Q.cs _).2 (Or.inl (hS i hi).1)) ?_
        have h2 := h0 i hi
        change 2 * bf Q δ (E1.lamP Q.chi true (v i)) = 0
        rw [h2, mul_zero]
      have e : E1.lamP Q.chi true (∑ i ∈ S, t i • v i) = ∑ i ∈ S, t i • E1.lamP Q.chi true (v i) := by
        rw [← HXF2AAux.lamL_apply, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, HXF2AAux.lamL_apply]
      have fs : ∀ β : Vs, E1.formP Q.M β (∑ i ∈ S, t i • E1.lamP Q.chi true (v i)) = ∑ i ∈ S, t i * E1.formP Q.M β (E1.lamP Q.chi true (v i)) := by
        intro β
        unfold E1.formP
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]; ring
      rw [← hy, e]
      refine ⟨?_, fun Ψ h1 h2 β₁ h3 => ?_⟩
      · rw [fs]; exact Finset.sum_eq_zero fun i hi => by rw [(hone i hi).1, mul_zero]
      · rw [fs]; exact Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (ht i hi) ((hone i hi).2 Ψ h1 h2 β₁ h3))
    have h5 : 2 * bf Q δ (E1.lamP Q.chi true b) = 0 := hw.2 b hb
    linarith
  intro b hb
  refine (hUD b).2 fun a ha => ?_
  have h1 : ∀ i ∈ S, bf Q (col Q true a) (E1.lamP Q.chi true (v i)) = 0 := fun i hi => by
    have := (hUD (v i)).1 (hS i hi).2 a ha
    rw [E_lam] at this; linarith
  have hr : col Q true a ∈ roots Q.cs := root_grp Q _ (hD a ha)
  rw [E_lam]
  rcases (F9.Glue.root_nonneg_or_nonpos Q.cs _ hr).1 with p | p
  · rw [key _ ⟨hr, p⟩ h1 b hb, neg_zero]
  · have h := key (-(col Q true a)) ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 hr, fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (p j)⟩
      (fun i hi => by rw [neg_bf, h1 i hi, neg_zero]) b hb
    rwa [neg_bf] at h

theorem E_sum (T : Finset Vs) (s : Vs → ℝ) (a : Vs) : E Q true a (∑ b ∈ T, s b • b) = ∑ b ∈ T, s b * E Q true a b := by
  rw [E_pre, bf_comm, bf_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_bf, bf_comm, E_pre]

theorem sum_E (T : Finset Vs) (s : Vs → ℝ) (a : Vs) : E Q true (∑ b ∈ T, s b • b) a = ∑ b ∈ T, s b * E Q true b a := by
  rw [E_right, bf_comm, bf_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_bf, bf_comm, E_right]

/-- the open cone of a level one face of positive roots with a fixed vector contains no simple root of `K`, and the face is stable -/
theorem fix_cone {T : Finset Vs} (h : Gc Q T) (s : Vs → ℝ) (hs : ∀ b ∈ T, 0 < s b) (hq : col Q true (∑ b ∈ T, s b • b) = ∑ b ∈ T, s b • b) :
    ∀ b ∈ T, col Q true b ∈ T := by
  classical
  set y := ∑ b ∈ T, s b • b with hy
  have pos : ∀ a ∈ T, 0 < E Q true a y ∧ 0 < E Q true y a := by
    intro a ha
    have hE := Eself Q (h.1 a ha).1
    rw [hy, E_sum, sum_E]
    constructor
    · refine Finset.sum_pos' (fun b hb => ?_) ⟨a, ha, by rw [hE]; exact mul_pos (hs a ha) (by norm_num)⟩
      rcases eq_or_ne a b with rfl | hne
      · rw [hE]; exact mul_nonneg (hs a ha).le (by norm_num)
      · exact mul_nonneg (hs b hb).le (h.2 a ha b hb hne)
    · refine Finset.sum_pos' (fun b hb => ?_) ⟨a, ha, by rw [hE]; exact mul_pos (hs a ha) (by norm_num)⟩
      rcases eq_or_ne a b with rfl | hne
      · rw [hE]; exact mul_nonneg (hs a ha).le (by norm_num)
      · exact mul_nonneg (hs b hb).le (h.2 b hb a ha hne.symm)
  have ns : ∀ a ∈ T, ∀ j, Q.chi.colour j = true → a ≠ simpleRoot j := by
    rintro a ha j hj rfl
    obtain ⟨h1, h2⟩ := pos _ ha
    have h3 := E_colcol Q (simpleRoot j) y
    rw [col_simple Q hj, hq, neg_E] at h3
    linarith
  have hT' : Gc Q (T.image (col Q true)) := by
    refine ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact col_pos Q (h.1 a ha) (ns a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
      rw [E_colcol]
      exact h.2 a' ha' a ha fun h => hne (by rw [h])
  have hinj : Function.Injective (col Q true) := fun a b h => by rw [← col_col Q true a, h, col_col]
  have hsum : ∑ b ∈ T, s b • b = ∑ b ∈ T.image (col Q true), s (col Q true b) • b := by
    rw [Finset.sum_image fun a _ b _ h => hinj h, ← hy, ← hq, hy, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, col_col]
  intro b hb
  have h1 := gc_uniq Q h hT' s (fun b => s (col Q true b)) (fun b hb => (hs b hb).le) (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [col_col]; exact (hs a ha).le) hsum (col Q true b)
  rw [if_pos (Finset.mem_image_of_mem _ hb), col_col] at h1
  by_contra hn
  rw [if_neg hn] at h1
  exact absurd h1 (hs b hb).ne

/-- **the extension at level one**: a stable level one face of positive roots of `U` lies in one whose span contains every fixed vector of `U` -/
theorem extend {U : Submodule ℝ Vs} (hN : Nc Q U) {X : Finset Vs} (hX : Gc Q X) (hXU : ∀ b ∈ X, b ∈ U) (hXq : ∀ b ∈ X, col Q true b ∈ X)
    (hUq : ∀ y ∈ U, col Q true y ∈ U) :
    ∃ T, Gc Q T ∧ X ⊆ T ∧ (∀ b ∈ T, b ∈ U) ∧ (∀ b ∈ T, col Q true b ∈ T) ∧ ∀ y ∈ U, col Q true y = y → y ∈ Submodule.span ℝ (T : Set Vs) := by
  classical
  let P : Finset Vs → Prop := fun T => Gc Q T ∧ X ⊆ T ∧ (∀ b ∈ T, b ∈ U) ∧ ∀ b ∈ T, col Q true b ∈ T
  have hsub : ∀ T, Gc Q T → T ⊆ aPos Q.cs := fun T h b hb => (F16.mem_aPos Q.cs b).2 (Or.inl (h.1 b hb))
  have hX' : X ∈ (aPos Q.cs).powerset.filter P := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hsub X hX), hX, Finset.Subset.refl X, hXU, hXq⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨X, hX'⟩
  obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hT).2
  refine ⟨T, h1, h2, h3, h4, fun y hy hq => ?_⟩
  by_contra hn
  obtain ⟨b, hb, hbU, hz⟩ : ∃ b, IsPosRoot Q b ∧ b ∈ U ∧ b + col Q true b ∉ Submodule.span ℝ (T : Set Vs) := by
    by_contra hall
    push Not at hall
    obtain ⟨⟨v, hv⟩, -⟩ := hN
    let f : Vs →ₗ[ℝ] Vs := LinearMap.id + col Q true
    have h5 : Submodule.span ℝ {b | IsPosRoot Q b ∧ b ∈ U} ≤ (Submodule.span ℝ (T : Set Vs)).comap f := Submodule.span_le.2 fun b hb => hall b hb.1 hb.2
    have h6 : y + col Q true y ∈ Submodule.span ℝ (T : Set Vs) := h5 (root_span Q hv hy)
    rw [hq, ← two_smul ℝ y] at h6
    exact hn ((Submodule.smul_mem_iff _ two_ne_zero).1 h6)
  set z := b + col Q true b with hzd
  have hbs : ∀ j, Q.chi.colour j = true → b ≠ simpleRoot j := by
    rintro j hj rfl
    apply hz
    rw [hzd, col_simple Q hj, add_neg_cancel]; exact Submodule.zero_mem _
  have hqb := col_pos Q hb hbs
  have hqz : col Q true z = z := by rw [hzd, map_add, col_col, add_comm]
  set x := ∑ t ∈ T, t with hx
  have hqx : col Q true x = x := by
    rw [hx, map_sum]
    exact Finset.sum_bij' (fun t _ => col Q true t) (fun t _ => col Q true t) h4 h4 (fun t _ => col_col Q true t) (fun t _ => col_col Q true t) fun t _ => rfl
  have step : ∀ n : ℕ, ∃ T', Gc Q T' ∧ (∀ b ∈ T', b ∈ U) ∧ (∀ b ∈ T', col Q true b ∈ T') ∧ ∃ s : Vs → ℝ, (∀ b ∈ T', 0 < s b) ∧ x + (1 / ((n : ℝ) + 1)) • z = ∑ b ∈ T', s b • b := by
    intro n
    have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨T', c1, c2, s, c3, c4⟩ := cone Q hN.2 (T.disjSum (Finset.univ : Finset Bool)) (Sum.elim (fun t : Vs => t) fun c => if c then b else col Q true b)
      (Sum.elim (fun _ => 1) fun _ => 1 / ((n : ℝ) + 1)) (by
        rintro (t | c) hi
        · have ht := Finset.inl_mem_disjSum.1 hi
          exact ⟨h1.1 t ht, h3 t ht⟩
        · cases c
          · exact ⟨hqb, hUq b hbU⟩
          · exact ⟨hb, hbU⟩) (by
        rintro (t | c) hi
        · exact zero_le_one
        · exact hε)
    have c5 : x + (1 / ((n : ℝ) + 1)) • z = ∑ b ∈ T', s b • b := by
      rw [← c4, Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, one_smul, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
      rw [hzd, smul_add]
    exact ⟨T', c1, c2, fix_cone Q c1 s c3 (by rw [← c5, map_add, map_smul, hqx, hqz]), s, c3, c5⟩
  choose F f1 f2 f3 s f4 f5 using step
  let G : ℕ → (aPos Q.cs).powerset := fun n => ⟨F n, Finset.mem_powerset.2 (hsub _ (f1 n))⟩
  obtain ⟨T', hinf⟩ := Finite.exists_infinite_fiber G
  have hS : (G ⁻¹' {T'}).Infinite := Set.infinite_coe_iff.1 hinf
  have hF : ∀ n ∈ G ⁻¹' {T'}, F n = T'.1 := fun n hn => congrArg Subtype.val hn
  obtain ⟨n1, hn1⟩ := hS.nonempty
  obtain ⟨n2, hn2, hlt⟩ := hS.exists_gt n1
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hel : e n2 < e n1 := by
    have : (n1 : ℝ) < n2 := by exact_mod_cast hlt
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hd : e n1 - e n2 ≠ 0 := (sub_pos.2 hel).ne'
  have g1 : Gc Q T'.1 := hF n1 hn1 ▸ f1 n1
  have g5 : ∀ n ∈ G ⁻¹' {T'}, x + e n • z = ∑ b ∈ T'.1, s n b • b := fun n hn => by rw [← hF n hn]; exact f5 n
  have g4 : ∀ n ∈ G ⁻¹' {T'}, ∀ b ∈ T'.1, 0 < s n b := fun n hn b hb => f4 n b (by rw [hF n hn]; exact hb)
  let r : Vs → ℝ := fun b => (e n1 - e n2)⁻¹ * (s n1 b - s n2 b)
  let p : Vs → ℝ := fun b => s n1 b - e n1 * r b
  have hr : ∑ b ∈ T'.1, r b • b = z := by
    have h5 : ∑ b ∈ T'.1, r b • b = (e n1 - e n2)⁻¹ • (∑ b ∈ T'.1, s n1 b • b - ∑ b ∈ T'.1, s n2 b • b) := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← sub_smul, smul_smul]
    rw [h5, ← g5 n1 hn1, ← g5 n2 hn2, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hp : ∑ b ∈ T'.1, p b • b = x := by
    have h5 : ∑ b ∈ T'.1, p b • b = ∑ b ∈ T'.1, s n1 b • b - e n1 • ∑ b ∈ T'.1, r b • b := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [sub_smul, smul_smul]
    rw [h5, hr, ← g5 n1 hn1, add_sub_cancel_right]
  have hpn : ∀ b ∈ T'.1, 0 ≤ p b := by
    intro b hb
    by_contra hneg
    push Not at hneg
    obtain ⟨N, hN'⟩ := exists_nat_gt (|r b| / -p b)
    obtain ⟨n, hn, hNn⟩ := hS.exists_gt N
    have h5 := gc_zero Q g1 (fun b => s n b - (p b + e n * r b)) (by
      have h6 : ∑ b ∈ T'.1, (s n b - (p b + e n * r b)) • b = ∑ b ∈ T'.1, s n b • b - (∑ b ∈ T'.1, p b • b + e n • ∑ b ∈ T'.1, r b • b) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [sub_smul, _root_.add_smul, smul_smul]
      rw [h6, hr, hp, g5 n hn, sub_self]) b hb
    have h7 := g4 n hn b hb
    have h8 : |r b| < -p b * ((n : ℝ) + 1) := by
      have h9 : (N : ℝ) < n := by exact_mod_cast hNn
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < -p b)).1 hN'
      nlinarith
    have h9 : e n * r b < -p b := by
      have h10 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [he]
      dsimp only
      rw [one_div, inv_mul_lt_iff₀ h10]
      have := le_abs_self (r b)
      linarith
    linarith
  have hTT : T ⊆ T'.1 := by
    intro t ht
    have h5 := gc_uniq Q h1 g1 (fun _ => 1) p (fun _ _ => zero_le_one) hpn (by rw [hp, hx]; exact Finset.sum_congr rfl fun b _ => one_smul ℝ b) t
    rw [if_pos ht] at h5
    by_contra hnt
    rw [if_neg hnt] at h5
    exact one_ne_zero h5
  have hne : T ≠ T'.1 := by
    intro h5
    apply hz
    rw [← hr, h5]
    exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span hb)
  have h6 := hmax T'.1 (Finset.mem_filter.2 ⟨T'.2, g1, h2.trans hTT, hF n1 hn1 ▸ f2 n1, hF n1 hn1 ▸ f3 n1⟩)
  exact absurd (Finset.card_lt_card (lt_of_le_of_ne hTT hne)) (not_lt.2 h6)

end Cone

end ODDLEM

namespace ODDLEM

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Orb
variable {V : Type} [LinearOrder V] {Y : Finset (Finset V)} {T : V → V}

theorem card_img {α β γ : Type} [DecidableEq β] [DecidableEq γ] (h : Finset α) (f : α → β) (g : α → γ) (hfg : ∀ x ∈ h, ∀ y ∈ h, g x = g y → f x = f y) :
    (h.image f).card ≤ (h.image g).card := by
  classical
  rcases h.eq_empty_or_nonempty with rfl | ⟨x0, -⟩
  · simp
  let φ : γ → β := fun t => if ht : ∃ x ∈ h, g x = t then f ht.choose else f x0
  refine Finset.card_le_card_of_surjOn φ ?_
  intro b hb
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
  refine ⟨g y, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy), ?_⟩
  have ht : ∃ x ∈ h, g x = g y := ⟨y, hy, rfl⟩
  change (if ht : ∃ x ∈ h, g x = g y then f ht.choose else f x0) = f y
  rw [dif_pos ht]
  exact hfg _ ht.choose_spec.1 y hy ht.choose_spec.2

theorem pair_atom (hY : IsComplex Y) {c : Finset V} (hc : c ∈ Y) (hT : c.image T = c) (h2 : ∀ v ∈ c, T (T v) = v) {v : V} (hv : v ∈ c) : ({v, T v} : Finset V) ∈ atoms Y T := by
  have hTv := OrbitApi.mem_of_image_eq hT hv
  refine mem_atoms_iff.2 ⟨hY.2 c hc _ (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hTv)), ⟨v, by simp⟩, ?_, fun t _ ht hn hTt => ?_⟩
  · rw [Finset.image_insert, Finset.image_singleton, h2 v hv, Finset.pair_comm]
  · refine Finset.Subset.antisymm ht ?_
    obtain ⟨x, hx⟩ := hn
    have hx2 := OrbitApi.mem_of_image_eq hTt hx
    rcases Finset.mem_insert.1 (ht hx) with rfl | hx'
    · exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hx2)
    · rw [Finset.mem_singleton] at hx'
      subst hx'
      rw [h2 v hv] at hx2
      exact Finset.insert_subset hx2 (Finset.singleton_subset_iff.2 hx)

/-- the orbit set of a stable face -/
def os (T : V → V) (c : Finset V) : Finset (AtomOf V) := (c.image fun v => ({v, T v} : Finset V)).map (AtomOf.emb V)

theorem os_union {c : Finset V} (hT : c.image T = c) : (os T c).biUnion AtomOf.val = c := by
  ext x
  unfold os
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    change x ∈ ({v, T v} : Finset V) at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · rw [Finset.mem_singleton.1 hx]; exact OrbitApi.mem_of_image_eq hT hv
  · intro hx
    refine ⟨AtomOf.emb V {x, T x}, Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ hx), ?_⟩
    change x ∈ ({x, T x} : Finset V)
    simp

theorem os_mem (hY : IsComplex Y) {c : Finset V} (hc : c ∈ Y) (hT : c.image T = c) (h2 : ∀ v ∈ c, T (T v) = v) : os T c ∈ orbitC Y T := by
  refine mem_orbitC_iff.2 ⟨fun A hA => ?_, by rw [os_union hT]; exact hc⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hA
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
  exact Finset.mem_map_of_mem _ (pair_atom hY hc hT h2 hv)

theorem os_eq (hY : IsComplex Y) {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) (h2 : ∀ v ∈ s.biUnion AtomOf.val, T (T v) = v) : s = os T (s.biUnion AtomOf.val) := by
  obtain ⟨hc, hT⟩ := union_stable hs
  have key : ∀ A ∈ s, ∀ v ∈ A.val, A.val = {v, T v} := by
    intro A hA v hv
    have hA2 := mem_atoms_iff.1 (atom_mem.1 ((mem_orbitC_iff.1 hs).1 hA))
    have hvc : v ∈ s.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
    have h3 := mem_atoms_iff.1 (pair_atom hY hc hT h2 hvc)
    exact (hA2.2.2.2 _ h3.1 (Finset.insert_subset hv (Finset.singleton_subset_iff.2 (OrbitApi.mem_of_image_eq hA2.2.2.1 hv))) h3.2.1 h3.2.2.1).symm
  ext A
  unfold os
  constructor
  · intro hA
    have hA2 := mem_atoms_iff.1 (atom_mem.1 ((mem_orbitC_iff.1 hs).1 hA))
    obtain ⟨v, hv⟩ := hA2.2.1
    refine Finset.mem_map.2 ⟨{v, T v}, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨A, hA, hv⟩), ?_⟩
    exact atom_ext (key A hA v hv).symm
  · intro hA
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨A', hA', hv'⟩ := Finset.mem_biUnion.1 hv
    have : AtomOf.emb V {v, T v} = A' := atom_ext (key A' hA' v hv').symm
    rw [this]; exact hA'

end Orb

section Frame
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

/-- `λ` as a linear map -/
noncomputable def LL : Vs →ₗ[ℝ] Vs := P1MK.sg true • (HXU06.U06dAux.lamE Q).toLinearMap

theorem LL_apply (a : Vs) : LL Q a = L Q true a := rfl

/-- frames, in the coded model (colour `true` of `Q.chi` is the class `K`) -/
structure Fr (A : Set Vs) (w : Q.G) (N : Finset Q.B) (V : Submodule ℝ Vs) (g : Q.G) : Prop where
  black : ∀ j ∈ N, Q.chi.colour j ≠ true
  nc : ∃ u, PRINTBR.absOrd Q.cs u (gm Q) ∧ V = PRINTBR.movSp Q.cs u
  stab : ∀ y ∈ V, col Q true y ∈ V
  zero : ∀ j ∈ N, ∀ y ∈ V, y j = 0
  conj : ∀ y ∈ V, grp Q w (grp Q g (LL Q y)) = -grp Q g (LL Q (col Q true y))
  fixN : ∀ j ∈ N, grp Q w (grp Q g (LL Q (simpleRoot j))) = grp Q g (LL Q (simpleRoot j))
  inV : ∀ y ∈ V, grp Q g (LL Q y) ∈ R3EVEN.flat Q.M A
  inN : ∀ j ∈ N, grp Q g (LL Q (simpleRoot j)) ∈ R3EVEN.flat Q.M A

/-- the vertex of a label on the sheet `z` -/
noncomputable def io (m : ℕ) (z : Q.G) (y : Lb) : Vx := cv Q m (y, grp Q z (vec Q m true y))

/-- the face of `h` on the sheet `z` -/
noncomputable def fc (m : ℕ) (h : Finset Lb) (z : Q.G) : Finset Vx := h.image (io Q m z)

/-- the label map of `S` on good labels -/
noncomputable def tau (m : ℕ) (y : Lb) : Lb := if y.2 = m + 1 then y else (col Q true y.1, m + 1 - y.2)

/-- the labels `-α_j`, `j ∈ J`, of `h` -/
noncomputable def Nh (m : ℕ) (h : Finset Lb) : Finset Q.B := by
  classical exact Finset.univ.filter fun j => Q.chi.colour j ≠ true ∧ (simpleRoot j, m + 1) ∈ h

/-- the positive labels of `h` -/
def pl (m : ℕ) (h : Finset Lb) : Finset Lb := h.filter fun x => 1 ≤ x.2 ∧ x.2 ≤ m

variable {m : ℕ}

theorem mem_Nh {h : Finset Lb} {j : Q.B} : j ∈ Nh Q m h ↔ Q.chi.colour j ≠ true ∧ (simpleRoot j, m + 1) ∈ h := by
  unfold Nh; simp

theorem mem_pl {h : Finset Lb} {x : Lb} : x ∈ pl Q m h ↔ x ∈ h ∧ 1 ≤ x.2 ∧ x.2 ≤ m := by unfold pl; rw [Finset.mem_filter]

/-- the good labels of a frame -/
def Gd (m : ℕ) (w z : Q.G) (h : Finset Lb) (x : Lb) : Prop :=
  (x.2 = m + 1 ∧ ∃ j, Q.chi.colour j ≠ true ∧ x.1 = simpleRoot j ∧ grp Q w (grp Q z (LL Q x.1)) = grp Q z (LL Q x.1)) ∨
    (1 ≤ x.2 ∧ x.2 ≤ m ∧ IsPosRoot Q x.1 ∧ (col Q true x.1, m + 1 - x.2) ∈ h ∧ grp Q w (grp Q z (LL Q x.1)) = -grp Q z (LL Q (col Q true x.1)))

theorem vec_mid {x : Lb} (h : 1 ≤ x.2 ∧ x.2 ≤ m) : vec Q m true x = LL Q x.1 := if_pos h
theorem vec_last {x : Lb} (h : x.2 = m + 1) : vec Q m true x = -LL Q x.1 := if_neg (by omega)

theorem gd_lab {w z : Q.G} {h : Finset Lb} {x : Lb} (hx : Gd Q m w z h x) : Lab Q m true x := by
  rcases hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, h3, -⟩
  · exact Or.inr (Or.inr ⟨h1, j, hj, he⟩)
  · exact Or.inl ⟨h3, h1, h2⟩

theorem sn_not {b : Vs} (h : IsPosRoot Q (col Q true b)) (hb : IsPosRoot Q b) : ¬ Sn Q true b := by
  rintro ⟨i, hi, rfl⟩
  rw [col_simple Q hi] at h
  exact neg_not_pos Q i h

include hχ in
/-- `S` on the vertices of a face with good labels -/
theorem Tw_io (hm : 1 ≤ m) {w z : Q.G} {h : Finset Lb} (hh : ∀ x ∈ h, Gd Q m w z h x) {x : Lb} (hx : x ∈ h) :
    Tw Q χ m false w (io Q m z x) = io Q m z (tau Q m x) ∧ tau Q m x ∈ h ∧ tau Q m (tau Q m x) = x := by
  unfold io
  rw [Tw_cv Q hχ hm false w (gd_lab Q (hh x hx))]
  change cv Q m (SS Q m true _) = _ ∧ _
  obtain ⟨b, c⟩ := x
  rcases hh _ hx with ⟨h1, j, hj, he, hw⟩ | ⟨h1, h2, h3, h4, hw⟩
  · dsimp only at h1 he hw
    subst h1
    have ht : tau Q m (b, m + 1) = (b, m + 1) := if_pos rfl
    rw [ht, ht, SS_last, vec_last Q rfl]
    refine ⟨?_, hx, rfl⟩
    dsimp only
    rw [map_neg, map_neg, hw]
  · dsimp only at h1 h2 h3 h4 hw
    have hq : IsPosRoot Q (col Q true b) := by
      rcases hh _ h4 with ⟨h5, -⟩ | ⟨-, -, h5, -⟩
      · dsimp only at h5; omega
      · exact h5
    have ht : tau Q m (b, c) = (col Q true b, m + 1 - c) := if_neg (by dsimp only; omega)
    have ht2 : tau Q m (col Q true b, m + 1 - c) = (b, c) := by
      unfold tau
      rw [if_neg (by dsimp only; omega)]
      dsimp only
      rw [col_col, show m + 1 - (m + 1 - c) = c by omega]
    rw [ht, SS_ord (sn_not Q hq h3) h2, vec_mid Q ⟨h1, h2⟩, vec_mid Q (x := (col Q true b, m + 1 - c)) (by dsimp only; omega)]
    dsimp only
    rw [hw, neg_neg]
    exact ⟨rfl, h4, ht2⟩

include hχ in
theorem gd_stable (hm : 1 ≤ m) {w z : Q.G} {h : Finset Lb} (hh : ∀ x ∈ h, Gd Q m w z h x) :
    (fc Q m h z).image (Tw Q χ m false w) = fc Q m h z ∧ ∀ v ∈ fc Q m h z, Tw Q χ m false w (Tw Q χ m false w v) = v := by
  have h2 : ∀ v ∈ fc Q m h z, Tw Q χ m false w (Tw Q χ m false w v) = v ∧ Tw Q χ m false w v ∈ fc Q m h z := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h3, h4, h5⟩ := Tw_io Q hχ hm hh hx
    rw [h3, (Tw_io Q hχ hm hh h4).1, h5]
    exact ⟨rfl, Finset.mem_image_of_mem _ h4⟩
  refine ⟨Finset.Subset.antisymm (Finset.image_subset_iff.2 fun v hv => (h2 v hv).2) fun v hv => ?_, fun v hv => (h2 v hv).1⟩
  exact Finset.mem_image.2 ⟨_, (h2 v hv).2, (h2 v hv).1⟩

theorem io_inj {z z' : Q.G} {x y : Lb} (hx : Lab Q m true x) (hy : Lab Q m true y) (he : io Q m z x = io Q m z' y) :
    x = y ∧ grp Q z (LL Q x.1) = grp Q z' (LL Q y.1) := by
  have h := cv_inj Q (u := (x, _)) (u' := (y, _)) hx hy he
  have h1 : x = y := congrArg Prod.fst h
  have h2 : grp Q z (vec Q m true x) = grp Q z' (vec Q m true y) := congrArg Prod.snd h
  subst h1
  refine ⟨rfl, ?_⟩
  unfold vec at h2
  split_ifs at h2
  · exact h2
  · rw [map_neg, map_neg, neg_inj] at h2; exact h2

include hχ in
/-- the labels of a stable face at an odd level are good -/
theorem gd_of (hm : 1 ≤ m) (ho : Odd m) {w z : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hc : fc Q m h z ∈ P1OF.cpfL Q.cs χ m)
    (hT : (fc Q m h z).image (Tw Q χ m false w) = fc Q m h z) : ∀ x ∈ h, Gd Q m w z h x := by
  obtain ⟨g0, z0, hg0, he, hb⟩ := stable_form Q hχ hm ho false w hc hT
  intro x hx
  have hnb : ¬ Bad Q m false x := by
    have h1 : io Q m z x ∈ fc Q m h z := Finset.mem_image_of_mem _ hx
    rw [he] at h1
    obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 h1
    have h3 := (io_inj Q (z := z0) (z' := z) (hg0.1 y hy) (hf.1 x hx) h2).1
    exact h3 ▸ hb y hy
  have h1 : Tw Q χ m false w (io Q m z x) ∈ fc Q m h z := OrbitApi.mem_of_image_eq hT (Finset.mem_image_of_mem _ hx)
  obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 h1
  unfold io at h2
  rw [Tw_cv Q hχ hm false w (hf.1 x hx)] at h2
  have h3 := cv_inj Q (u := (y, _)) (u' := GG Q m false (x, grp Q w (grp Q z (vec Q m true x)))) (hf.1 y hy) (GG_lab Q hm false (u := (x, _)) (hf.1 x hx)) h2
  change _ = SS Q m true _ at h3
  obtain ⟨b, c⟩ := x
  rcases hf.1 _ hx with ⟨p1, p2, p3⟩ | ⟨p1, i, hi, p2⟩ | ⟨p1, j, hj, p2⟩
  · right
    dsimp only at p1 p2 p3
    have hs : ¬ Sn Q true b := fun h => hnb ⟨h, p3⟩
    rw [SS_ord hs p3, vec_mid Q (x := (b, c)) ⟨p2, p3⟩] at h3
    have h4 : y = (col Q true b, m + 1 - c) := congrArg Prod.fst h3
    have h5 : grp Q z (vec Q m true y) = -grp Q w (grp Q z (LL Q b)) := congrArg Prod.snd h3
    refine ⟨p2, p3, p1, h4 ▸ hy, ?_⟩
    rw [h4, vec_mid Q (by dsimp only; omega)] at h5
    dsimp only at h5 ⊢
    rw [h5, neg_neg]
  · exact absurd ⟨⟨i, hi, p2⟩, by rw [p1]; omega⟩ hnb
  · left
    dsimp only at p1 p2
    subst p1
    rw [SS_last, vec_last Q (x := (b, m + 1)) rfl] at h3
    have h4 : y = (b, m + 1) := congrArg Prod.fst h3
    have h5 : grp Q z (vec Q m true y) = grp Q w (grp Q z (-LL Q b)) := congrArg Prod.snd h3
    refine ⟨rfl, j, hj, p2, ?_⟩
    rw [h4, vec_last Q rfl] at h5
    simp only [map_neg, neg_inj] at h5
    exact h5.symm

theorem mem_flat_smul {A : Set Vs} {y : Vs} (h : -y ∈ R3EVEN.flat Q.M A) : y ∈ R3EVEN.flat Q.M A := by
  have := (R3EVEN.flat Q.M A).neg_mem h
  rwa [neg_neg] at this

/-- **the frame of a stable face** -/
theorem fr_of (hm : 1 ≤ m) {A : Set Vs} {w z : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hh : ∀ x ∈ h, Gd Q m w z h x)
    (hA : ∀ v ∈ fc Q m h z, v.pt ∈ R3EVEN.flat Q.M A) : Fr Q A w (Nh Q m h) (Sp Q (pl Q m h)) z := by
  have hp : ∀ x ∈ pl Q m h, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ (col Q true x.1, m + 1 - x.2) ∈ pl Q m h ∧
      grp Q w (grp Q z (LL Q x.1)) = -grp Q z (LL Q (col Q true x.1)) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hh x h1 with ⟨h4, -⟩ | ⟨-, -, h4, h5, h6⟩
    · omega
    · exact ⟨h4, h2, h3, (mem_pl Q).2 ⟨h5, by dsimp only; omega⟩, h6⟩
  have sp : ∀ (F : Vs →ₗ[ℝ] Vs) (S : Submodule ℝ Vs), (∀ x ∈ pl Q m h, F x.1 ∈ S) → ∀ y ∈ Sp Q (pl Q m h), F y ∈ S := by
    intro F S hF y hy
    have : Sp Q (pl Q m h) ≤ S.comap F := Submodule.span_le.2 (by rintro b ⟨x, hx, rfl⟩; exact hF x hx)
    exact this hy
  have hflat : ∀ x ∈ h, grp Q z (vec Q m true x) ∈ R3EVEN.flat Q.M A := fun x hx => hA (io Q m z x) (Finset.mem_image_of_mem _ hx)
  refine ⟨fun j hj => ((mem_Nh Q).1 hj).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, h1, h2, -⟩ := frame_mov Q (pl Q m h) (fun x hx => (hp x hx).1.1) (face_ord Q hf (Finset.filter_subset _ _) fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩)
    exact ⟨u, h1, h2⟩
  · exact sp (col Q true) _ fun x hx => Submodule.subset_span ⟨_, (hp x hx).2.2.2.1, rfl⟩
  · intro j hj y hy
    obtain ⟨h1, h2⟩ := (mem_Nh Q).1 hj
    have : Sp Q (pl Q m h) ≤ LinearMap.ker (Finsupp.lapply j : Vs →ₗ[ℝ] ℝ) := Submodule.span_le.2 (by
      rintro b ⟨x, hx, rfl⟩
      obtain ⟨p1, p2, p3, -⟩ := hp x hx
      have h3 := (hf.2 x ((mem_pl Q).1 hx).1 _ h2 (fun he => by have := congrArg Prod.snd he; dsimp only at this; omega)).1 (by dsimp only; omega)
      dsimp only at h3
      rw [E_first Q h1] at h3
      change x.1 j = 0
      linarith)
    exact this hy
  · intro y hy
    have := sp ((grp Q w) ∘ₗ (grp Q z) ∘ₗ (LL Q) + (grp Q z) ∘ₗ (LL Q) ∘ₗ (col Q true)) ⊥ (fun x hx => by
      rw [Submodule.mem_bot]
      change grp Q w (grp Q z (LL Q x.1)) + grp Q z (LL Q (col Q true x.1)) = 0
      rw [(hp x hx).2.2.2.2]; abel) y hy
    rw [Submodule.mem_bot] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro j hj
    obtain ⟨h1, h2⟩ := (mem_Nh Q).1 hj
    rcases hh _ h2 with ⟨-, j', -, -, h3⟩ | ⟨-, h3, -⟩
    · exact h3
    · dsimp only at h3; omega
  · refine sp ((grp Q z) ∘ₗ (LL Q)) _ fun x hx => ?_
    have := hflat x ((mem_pl Q).1 hx).1
    rwa [vec_mid Q ((mem_pl Q).1 hx).2] at this
  · intro j hj
    have := hflat _ ((mem_Nh Q).1 hj).2
    rw [vec_last Q rfl, map_neg] at this
    exact mem_flat_smul Q this

/-- the labels of a frame with a set `D` of positive labels -/
noncomputable def lb (m : ℕ) (D : Finset Lb) (N : Finset Q.B) : Finset Lb := by
  classical exact D ∪ N.image fun j => (simpleRoot j, m + 1)

theorem mem_lb {D : Finset Lb} {N : Finset Q.B} {x : Lb} : x ∈ lb Q m D N ↔ x ∈ D ∨ ∃ j ∈ N, (simpleRoot j, m + 1) = x := by
  unfold lb; rw [Finset.mem_union, Finset.mem_image]

/-- **a stable face from a frame** -/
theorem face_of (hm : 1 ≤ m) {A : Set Vs} {w g : Q.G} {N : Finset Q.B} {V : Submodule ℝ Vs} (hF : Fr Q A w N V g) {D : Finset Lb}
    (hD : ∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ x.1 ∈ V ∧ (col Q true x.1, m + 1 - x.2) ∈ D) (hR : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Rel Q true x y) :
    Face Q m true (lb Q m D N) ∧ (∀ x ∈ lb Q m D N, Gd Q m w g (lb Q m D N) x) ∧ ∀ v ∈ fc Q m (lb Q m D N) g, v.pt ∈ R3EVEN.flat Q.M A := by
  have hg : ∀ x ∈ lb Q m D N, Gd Q m w g (lb Q m D N) x := by
    intro x hx
    rcases (mem_lb Q).1 hx with hx | ⟨j, hj, rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hD x hx
      exact Or.inr ⟨h2, h3, h1, (mem_lb Q).2 (Or.inl h5), hF.conj _ h4⟩
    · exact Or.inl ⟨rfl, j, hF.black j hj, rfl, hF.fixN j hj⟩
  have mix : ∀ x ∈ D, ∀ j ∈ N, Rel Q true x (simpleRoot j, m + 1) := by
    intro x hx j hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD x hx
    refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩
    · dsimp only
      rw [E_first Q (hF.black j hj), hF.zero j hj _ h4, zero_div]
    · dsimp only at h; omega
    · dsimp only at h; omega
  refine ⟨⟨fun x hx => gd_lab Q (hg x hx), fun x hx y hy hne => ?_⟩, hg, fun v hv => ?_⟩
  · rcases (mem_lb Q).1 hx with hx | ⟨j, hj, rfl⟩ <;> rcases (mem_lb Q).1 hy with hy | ⟨j', hj', rfl⟩
    · exact hR x hx y hy hne
    · exact mix x hx j' hj'
    · exact rel_symm Q (mix y hy j hj)
    · have hjj : j ≠ j' := fun h => hne (by rw [h])
      refine ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
      dsimp only
      rw [E_first Q (hF.black j' hj'), E_first Q (hF.black j hj), simple_ne Q hjj, simple_ne Q hjj.symm]
      norm_num
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    change grp Q g (vec Q m true x) ∈ _
    rcases (mem_lb Q).1 hx with hx | ⟨j, hj, rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hD x hx
      rw [vec_mid Q ⟨h2, h3⟩]; exact hF.inV _ h4
    · rw [vec_last Q rfl, map_neg]
      exact (R3EVEN.flat Q.M A).neg_mem (hF.inN j hj)

end Frame

end ODDLEM

namespace ODDLEM

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Sat
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

/-- the fixed space of `q = c_K` -/
noncomputable def Fq : Submodule ℝ Vs := LinearMap.ker (col Q true - LinearMap.id)

theorem mem_Fq {y : Vs} : y ∈ Fq Q ↔ col Q true y = y := by
  unfold Fq; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem sp_ind (D : Finset Lb) (hD : Module.finrank ℝ (Sp Q D) = D.card) : LinearIndependent ℝ fun x : D => x.1.1 := by
  have h : {b : Vs | ∃ x ∈ D, b = x.1} = Set.range fun x : D => x.1.1 := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, ← hD]
  unfold Sp Set.finrank
  rw [h]

variable {m : ℕ}

open Classical in
/-- the orbit of a label -/
noncomputable def cl (m : ℕ) (x : Lb) : Finset Lb := {x, tau Q m x}

/-- the vector of an orbit -/
noncomputable def ev (t : Finset Lb) : Vs := ∑ x ∈ t, x.1

theorem ev_cl (x : Lb) (hq : (tau Q m x).1 = col Q true x.1) : ∃ c : ℝ, c ≠ 0 ∧ x.1 + col Q true x.1 = c • ev Q (cl Q m x) := by
  classical
  unfold ev cl
  by_cases h : x = tau Q m x
  · refine ⟨2, two_ne_zero, ?_⟩
    rw [← h, Finset.pair_eq_singleton, Finset.sum_singleton, ← hq, ← h, two_smul]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [Finset.sum_pair h, hq, one_smul]

theorem orb_count (D : Finset Lb) (hD : Module.finrank ℝ (Sp Q D) = D.card) (ht : ∀ x ∈ D, tau Q m x ∈ D ∧ tau Q m (tau Q m x) = x ∧ (tau Q m x).1 = col Q true x.1) :
    Module.finrank ℝ (Sp Q D ⊓ Fq Q : Submodule ℝ Vs) = (D.image (cl Q m)).card := by
  classical
  have hcl : ∀ x ∈ D, ∀ y ∈ D, y ∈ cl Q m x ↔ cl Q m y = cl Q m x := by
    intro x hx y hy
    unfold cl
    constructor
    · intro h
      rcases Finset.mem_insert.1 h with rfl | h
      · rfl
      · rw [Finset.mem_singleton] at h
        rw [h, (ht x hx).2.1, Finset.pair_comm]
    · intro h; rw [← h]; simp
  have hmem : ∀ x ∈ D, ∀ y ∈ cl Q m x, y ∈ D := by
    intro x hx y hy
    unfold cl at hy
    rcases Finset.mem_insert.1 hy with rfl | h
    · exact hx
    · rw [Finset.mem_singleton.1 h]; exact (ht x hx).1
  have hi := sp_ind Q D hD
  have hind : LinearIndependent ℝ fun A : (D.image (cl Q m)) => ev Q A.1 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : Finset Lb → ℝ := fun t => if h : t ∈ D.image (cl Q m) then g ⟨t, h⟩ else 0
    have hg' : ∀ A : (D.image (cl Q m)), g' A.1 = g A := fun A => dif_pos A.2
    have h1 : ∑ A ∈ D.image (cl Q m), g' A • ev Q A = 0 := by
      rw [← Finset.sum_coe_sort, ← hg]
      exact Finset.sum_congr rfl fun A _ => by rw [hg']
    have h2 : ∑ x ∈ D, g' (cl Q m x) • x.1 = 0 := by
      rw [← h1, ← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (cl Q m) hx)]
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hA
      have h3 : cl Q m x = D.filter fun y => cl Q m y = cl Q m x := by
        ext y; rw [Finset.mem_filter]
        exact ⟨fun h => ⟨hmem x hx y h, (hcl x hx y (hmem x hx y h)).1 h⟩, fun h => (hcl x hx y h.1).2 h.2⟩
      unfold ev
      rw [Finset.smul_sum]
      exact Finset.sum_congr h3.symm fun y hy => by rw [(hcl x hx y (hmem x hx y hy)).1 hy]
    have h3 := Fintype.linearIndependent_iff.1 hi (fun x => g' (cl Q m x.1)) (by
      rw [← h2]; exact Finset.sum_coe_sort D fun x => g' (cl Q m x) • x.1)
    intro A
    obtain ⟨x, hx, he⟩ := Finset.mem_image.1 A.2
    rw [← hg', ← he]
    exact h3 ⟨x, hx⟩
  have hsp : Submodule.span ℝ (Set.range fun A : (D.image (cl Q m)) => ev Q A.1) = Sp Q D ⊓ Fq Q := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨A, rfl⟩
      obtain ⟨x, hx, he⟩ := Finset.mem_image.1 A.2
      obtain ⟨c, hc, h1⟩ := ev_cl Q x (ht x hx).2.2
      have h2 : ev Q A.1 = c⁻¹ • (x.1 + col Q true x.1) := by rw [h1, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]
      dsimp only
      rw [h2]
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩) (Submodule.subset_span ⟨_, (ht x hx).1, (ht x hx).2.2.symm⟩)), ?_⟩
      exact (mem_Fq Q).2 (by rw [map_smul, map_add, col_col, add_comm])
    · rintro y ⟨hy, hq⟩
      have h1 : Sp Q D ≤ (Submodule.span ℝ (Set.range fun A : (D.image (cl Q m)) => ev Q A.1)).comap (LinearMap.id + col Q true) := Submodule.span_le.2 (by
        rintro b ⟨x, hx, rfl⟩
        obtain ⟨c, hc, h1⟩ := ev_cl Q x (ht x hx).2.2
        change x.1 + col Q true x.1 ∈ Submodule.span ℝ (Set.range fun A : (D.image (cl Q m)) => ev Q A.1)
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, Finset.mem_image_of_mem _ hx⟩, rfl⟩))
      have h2 : y + col Q true y ∈ Submodule.span ℝ (Set.range fun A : (D.image (cl Q m)) => ev Q A.1) := h1 hy
      rw [(mem_Fq Q).1 hq, ← two_smul ℝ y] at h2
      exact (Submodule.smul_mem_iff _ two_ne_zero).1 h2
  rw [← hsp, finrank_span_eq_card hind, Fintype.card_coe]

include hχ in
/-- **the count**: the number of atoms of a stable face is the count of its frame -/
theorem count_eq (hm : 1 ≤ m) {w z : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hh : ∀ x ∈ h, Gd Q m w z h x) :
    (os (Tw Q χ m false w) (fc Q m h z)).card = (Nh Q m h).card + Module.finrank ℝ (Sp Q (pl Q m h) ⊓ Fq Q : Submodule ℝ Vs) := by
  classical
  have htau := fun x hx => Tw_io Q hχ hm hh (x := x) hx
  have hp : ∀ x ∈ pl Q m h, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ tau Q m x = (col Q true x.1, m + 1 - x.2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hh x h1 with ⟨h4, -⟩ | ⟨-, -, h4, -⟩
    · omega
    · exact ⟨h4, h2, h3, if_neg (by omega)⟩
  obtain ⟨-, -, -, hfr⟩ := frame_mov Q (pl Q m h) (fun x hx => (hp x hx).1.1) (face_ord Q hf (Finset.filter_subset _ _) fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩)
  rw [orb_count Q (m := m) (pl Q m h) hfr fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hp x hx
    have h5 := ((mem_pl Q).1 hx).1
    refine ⟨(mem_pl Q).2 ⟨(htau x h5).2.1, ?_⟩, (htau x h5).2.2, by rw [h4]⟩
    rw [h4]; dsimp only; omega]
  have e1 : (os (Tw Q χ m false w) (fc Q m h z)).card = (h.image (cl Q m)).card := by
    unfold os fc
    rw [Finset.card_map, Finset.image_image]
    have hT : ∀ x ∈ h, ({io Q m z x, Tw Q χ m false w (io Q m z x)} : Finset Vx) = (cl Q m x).image (io Q m z) := by
      intro x hx
      unfold cl
      rw [Finset.image_insert, Finset.image_singleton, (htau x hx).1]
    refine le_antisymm (card_img h _ _ fun x hx y hy he => ?_) (card_img h _ _ fun x hx y hy he => ?_)
    · rw [Function.comp_apply, Function.comp_apply, hT x hx, hT y hy, he]
    · rw [Function.comp_apply, Function.comp_apply, hT x hx, hT y hy] at he
      have h1 : io Q m z x ∈ (cl Q m y).image (io Q m z) := by
        rw [← he]; exact Finset.mem_image_of_mem _ (by unfold cl; simp)
      obtain ⟨t, ht, h2⟩ := Finset.mem_image.1 h1
      unfold cl at ht ⊢
      rcases Finset.mem_insert.1 ht with rfl | ht
      · rw [(io_inj Q (z := z) (z' := z) (hf.1 _ hy) (hf.1 x hx) h2).1]
      · rw [Finset.mem_singleton.1 ht] at h2
        rw [← (io_inj Q (z := z) (z' := z) (hf.1 _ (htau y hy).2.1) (hf.1 x hx) h2).1, (htau y hy).2.2, Finset.pair_comm]
  have e2 : h = pl Q m h ∪ (Nh Q m h).image fun j => (simpleRoot j, m + 1) := by
    ext x
    rw [Finset.mem_union, mem_pl, Finset.mem_image]
    constructor
    · intro hx
      rcases hh x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
      · have hxe : (simpleRoot j, m + 1) = x := Prod.ext he.symm h1.symm
        exact Or.inr ⟨j, (mem_Nh Q).2 ⟨hj, hxe ▸ hx⟩, hxe⟩
      · exact Or.inl ⟨hx, h1, h2⟩
    · rintro (h1 | ⟨j, hj, rfl⟩)
      · exact h1.1
      · exact ((mem_Nh Q).1 hj).2
  have e3 : ∀ j : Q.B, cl Q m (simpleRoot j, m + 1) = {(simpleRoot j, m + 1)} := fun j => by
    have : tau Q m (simpleRoot j, m + 1) = (simpleRoot j, m + 1) := if_pos rfl
    unfold cl; rw [this, Finset.pair_eq_singleton]
  rw [e1]
  conv_lhs => rw [e2]
  rw [Finset.image_union, Finset.card_union_of_disjoint, add_comm]
  · congr 1
    rw [Finset.image_image, Finset.card_image_of_injective]
    intro i j hij
    simp only [Function.comp_apply, e3, Finset.singleton_inj, Prod.mk.injEq, and_true] at hij
    exact simple_inj Q hij
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 ht'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rw [e3] at he
    have : x ∈ cl Q m x := by unfold cl; simp
    rw [← he, Finset.mem_singleton] at this
    have h1 := (hp x hx).2.2.1
    rw [this] at h1
    dsimp only at h1
    omega

set_option maxHeartbeats 1600000 in
/-- **a larger stable face from a frame above** -/
theorem grow {k : ℕ} (hk : m = 2 * k + 1) {A : Set Vs} {w z g : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hh : ∀ x ∈ h, Gd Q m w z h x)
    {N : Finset Q.B} {V : Submodule ℝ Vs} (hF : Fr Q A w N V g) (hN : Nh Q m h ⊆ N) (hV : Sp Q (pl Q m h) ≤ V) :
    ∃ h', Face Q m true h' ∧ (∀ x ∈ h', Gd Q m w g h' x) ∧ (∀ v ∈ fc Q m h' g, v.pt ∈ R3EVEN.flat Q.M A) ∧ h ⊆ h' ∧
      (h' ⊆ h → N ⊆ Nh Q m h ∧ V ⊓ Fq Q ≤ Sp Q (pl Q m h) ⊓ Fq Q) := by
  classical
  have hp : ∀ x ∈ pl Q m h, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ (col Q true x.1, m + 1 - x.2) ∈ pl Q m h ∧ x.1 ∈ V := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hh x h1 with ⟨h4, -⟩ | ⟨-, -, h4, h5, -⟩
    · omega
    · exact ⟨h4, h2, h3, (mem_pl Q).2 ⟨h5, by dsimp only; omega⟩, hV (Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  have hord : Ord Q (pl Q m h) := face_ord Q hf (Finset.filter_subset _ _) fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩
  set P := pl Q m h with hP
  have hrel : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Rel Q true x y := fun x hx y hy hne => hf.2 x ((mem_pl Q).1 hx).1 y ((mem_pl Q).1 hy).1 hne
  set Dm := P.filter fun x => x.2 ≤ k with hDm
  set Dp := P.filter fun x => k + 2 ≤ x.2 with hDp
  set Xc := P.filter fun x => x.2 = k + 1 with hXc
  have mm : ∀ {x}, x ∈ Dm ↔ x ∈ P ∧ x.2 ≤ k := fun {x} => Finset.mem_filter
  have mp : ∀ {x}, x ∈ Dp ↔ x ∈ P ∧ k + 2 ≤ x.2 := fun {x} => Finset.mem_filter
  have mx : ∀ {x}, x ∈ Xc ↔ x ∈ P ∧ x.2 = k + 1 := fun {x} => Finset.mem_filter
  have hlt : ∀ x ∈ P, ∀ y ∈ P, x.2 < y.2 → E Q true x.1 y.1 = 0 := fun x hx y hy hl => (hrel x hx y hy fun h => by rw [h] at hl; exact lt_irrefl _ hl).1 hl
  have sm : ∀ x ∈ Dm, (col Q true x.1, m + 1 - x.2) ∈ Dp := fun x hx => by
    obtain ⟨h1, h2⟩ := mm.1 hx
    exact mp.2 ⟨(hp x h1).2.2.2.1, by dsimp only; omega⟩
  have sp : ∀ x ∈ Dp, (col Q true x.1, m + 1 - x.2) ∈ Dm := fun x hx => by
    obtain ⟨h1, h2⟩ := mp.1 hx
    exact mm.2 ⟨(hp x h1).2.2.2.1, by dsimp only; omega⟩
  -- the central space
  obtain ⟨u, hu, hVu⟩ := hF.nc
  have hncV : Nc Q V := hVu ▸ nc_mov Q hu
  set U := Cu Q (Cv Q V Dp) Dm with hU
  have mU : ∀ {y}, y ∈ U ↔ (y ∈ V ∧ ∀ x ∈ Dp, E Q true y x.1 = 0) ∧ ∀ x ∈ Dm, E Q true x.1 y = 0 := Iff.rfl
  have hncU : Nc Q U := by
    refine nc_Cu Q (nc_Cv Q hncV Dp (fun x hx => ⟨(hp x (mp.1 hx).1).1.1, (hp x (mp.1 hx).1).2.2.2.2⟩) (ord_mono Q hord (Finset.filter_subset _ _))) Dm
      (fun x hx => ⟨(hp x (mm.1 hx).1).1.1, (hp x (mm.1 hx).1).2.2.2.2, fun y hy => ?_⟩) (ord_mono Q hord (Finset.filter_subset _ _))
    exact hlt x (mm.1 hx).1 y (mp.1 hy).1 (by have := (mm.1 hx).2; have := (mp.1 hy).2; omega)
  have hUq : ∀ y ∈ U, col Q true y ∈ U := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := mU.1 hy
    refine mU.2 ⟨⟨hF.stab y h1, fun x hx => ?_⟩, fun x hx => ?_⟩
    · have := h3 _ (sp x hx)
      dsimp only at this
      rw [← col_col Q true x.1, E_colcol]; exact this
    · have := h2 _ (sm x hx)
      dsimp only at this
      rw [← col_col Q true x.1, E_colcol]; exact this
  have hX : Gc Q (Xc.image Prod.fst) := by
    refine ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      exact (hp x (mx.1 hx).1).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb'
      exact ((hrel x (mx.1 hx).1 y (mx.1 hy).1 fun h => hne (by rw [h])).2.2 ((mx.1 hx).2.trans (mx.1 hy).2.symm)).1
  have hXU : ∀ b ∈ Xc.image Prod.fst, b ∈ U := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h1, h2⟩ := mx.1 hx
    refine mU.2 ⟨⟨(hp x h1).2.2.2.2, fun y hy => ?_⟩, fun y hy => ?_⟩
    · exact hlt x h1 y (mp.1 hy).1 (by have := (mp.1 hy).2; omega)
    · exact hlt y (mm.1 hy).1 x h1 (by have := (mm.1 hy).2; omega)
  have hXq : ∀ b ∈ Xc.image Prod.fst, col Q true b ∈ Xc.image Prod.fst := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h1, h2⟩ := mx.1 hx
    exact Finset.mem_image.2 ⟨_, mx.2 ⟨(hp x h1).2.2.2.1, by dsimp only; omega⟩, rfl⟩
  obtain ⟨T, hT, hXT, hTU, hTq, hTs⟩ := extend Q hncU hX hXU hXq hUq
  -- the new labels
  set D := Dm ∪ Dp ∪ T.image (fun b => (b, k + 1)) with hD
  have mD : ∀ {x}, x ∈ D ↔ (x ∈ Dm ∨ x ∈ Dp) ∨ (x.1 ∈ T ∧ x.2 = k + 1) := fun {x} => by
    rw [hD, Finset.mem_union, Finset.mem_union, Finset.mem_image]
    refine or_congr_right ⟨?_, fun h => ⟨x.1, h.1, Prod.ext rfl h.2.symm⟩⟩
    rintro ⟨b, hb, rfl⟩; exact ⟨hb, rfl⟩
  have hDg : ∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ x.1 ∈ V ∧ (col Q true x.1, m + 1 - x.2) ∈ D := by
    intro x hx
    rcases mD.1 hx with (h1 | h1) | ⟨h1, h2⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := hp x (mm.1 h1).1
      exact ⟨p1, p2, p3, p5, mD.2 (Or.inl (Or.inr (sm x h1)))⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := hp x (mp.1 h1).1
      exact ⟨p1, p2, p3, p5, mD.2 (Or.inl (Or.inl (sp x h1)))⟩
    · exact ⟨hT.1 _ h1, by omega, by omega, (mU.1 (hTU _ h1)).1.1, mD.2 (Or.inr ⟨hTq _ h1, by dsimp only; omega⟩)⟩
  have mix : ∀ x, x ∈ Dm ∨ x ∈ Dp → ∀ y : Lb, y.1 ∈ T → y.2 = k + 1 → Rel Q true x y := by
    intro x hx y hy hy2
    obtain ⟨⟨-, h2⟩, h3⟩ := mU.1 (hTU _ hy)
    rcases hx with hx | hx
    · have := (mm.1 hx).2
      exact ⟨fun _ => h3 x hx, fun h => by omega, fun h => by omega⟩
    · have := (mp.1 hx).2
      exact ⟨fun h => by omega, fun _ => h2 x hx, fun h => by omega⟩
  have old : ∀ x, x ∈ Dm ∨ x ∈ Dp → x ∈ P := fun x hx => hx.elim (fun h => (mm.1 h).1) fun h => (mp.1 h).1
  have hR : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Rel Q true x y := by
    intro x hx y hy hne
    rcases mD.1 hx with h1 | ⟨h1, h2⟩ <;> rcases mD.1 hy with h3 | ⟨h3, h4⟩
    · exact hrel x (old x h1) y (old y h3) hne
    · exact mix x h1 y h3 h4
    · exact rel_symm Q (mix y h3 x h1 h2)
    · have hne' : x.1 ≠ y.1 := fun h => hne (Prod.ext h (h2.trans h4.symm))
      exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨hT.2 _ h1 _ h3 hne', hT.2 _ h3 _ h1 hne'.symm⟩⟩
  obtain ⟨r1, r2, r3⟩ := face_of Q (by omega) hF hDg hR
  have hPD : P ⊆ D := by
    intro x hx
    rcases Nat.lt_trichotomy x.2 (k + 1) with h1 | h1 | h1
    · exact mD.2 (Or.inl (Or.inl (mm.2 ⟨hx, by omega⟩)))
    · exact mD.2 (Or.inr ⟨hXT (Finset.mem_image_of_mem _ (mx.2 ⟨hx, h1⟩)), h1⟩)
    · exact mD.2 (Or.inl (Or.inr (mp.2 ⟨hx, by omega⟩)))
  refine ⟨lb Q m D N, r1, r2, r3, fun x hx => ?_, fun hs => ⟨fun j hj => ?_, ?_⟩⟩
  · rcases hh x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
    · have hxe : (simpleRoot j, m + 1) = x := Prod.ext he.symm h1.symm
      exact (mem_lb Q).2 (Or.inr ⟨j, hN ((mem_Nh Q).2 ⟨hj, hxe ▸ hx⟩), hxe⟩)
    · exact (mem_lb Q).2 (Or.inl (hPD ((mem_pl Q).2 ⟨hx, h1, h2⟩)))
  · exact (mem_Nh Q).2 ⟨hF.black j hj, hs ((mem_lb Q).2 (Or.inr ⟨j, hj, rfl⟩))⟩
  · -- the fixed vectors
    have hTP : ∀ b ∈ T, b ∈ Sp Q P := fun b hb => by
      have h1 : (b, k + 1) ∈ h := hs ((mem_lb Q).2 (Or.inl (mD.2 (Or.inr ⟨hb, rfl⟩))))
      exact Submodule.subset_span ⟨(b, k + 1), (mem_pl Q).2 ⟨h1, by dsimp only; omega⟩, rfl⟩
    rintro y ⟨hy, hq⟩
    refine ⟨?_, hq⟩
    rw [SetLike.mem_coe, mem_Fq] at hq
    have tri : ∀ D' : Finset Lb, D' ⊆ Dm → ∃ v ∈ Sp Q P, v ∈ V ∧ col Q true v = v ∧ ∀ x ∈ D', E Q true x.1 (y - v) = 0 := by
      intro D' hD'
      induction D' using Finset.induction_on_max_value (P1MK.pos Q true) with
      | empty => exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, map_zero _, by simp⟩
      | insert a s ha hmx ih =>
        obtain ⟨v, h1, h2, h3, h4⟩ := ih ((Finset.subset_insert a s).trans hD')
        have haD := hD' (Finset.mem_insert_self a s)
        have haP := (mm.1 haD).1
        have hqP := (mp.1 (sm a haD))
        set c := 2 * E Q true a.1 (y - v) with hc
        have hsub : ∀ x ∈ Dm, E Q true x.1 (col Q true a.1) = 0 := fun x hx =>
          hlt x (mm.1 hx).1 (col Q true a.1, m + 1 - a.2) hqP.1 (lt_of_le_of_lt (mm.1 hx).2 (lt_of_lt_of_le (by omega) hqP.2))
        refine ⟨v + c • (a.1 + col Q true a.1), Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨a, haP, rfl⟩) (Submodule.subset_span ⟨_, hqP.1, rfl⟩))),
          Submodule.add_mem _ h2 (Submodule.smul_mem _ _ (Submodule.add_mem _ (hp a haP).2.2.2.2 (hF.stab _ (hp a haP).2.2.2.2))), ?_, fun x hx => ?_⟩
        · rw [map_add, map_smul, map_add, col_col, h3, add_comm a.1]
        · have e : y - (v + c • (a.1 + col Q true a.1)) = (y - v) + (-c) • (a.1 + col Q true a.1) := by module
          have hxD : x ∈ Dm := hD' hx
          rw [e, Ea, Es, Ea, hsub x hxD]
          rcases Finset.mem_insert.1 hx with rfl | hx
          · rw [Eself Q (hp x haP).1.1, hc]; ring
          · rw [h4 x hx, hord x (mm.1 hxD).1 a haP (fun h => ha (h ▸ hx)) (hmx x hx)]; ring
    obtain ⟨v, h1, h2, h3, h4⟩ := tri Dm (Finset.Subset.refl _)
    have h5 : col Q true (y - v) = y - v := by rw [map_sub, hq, h3]
    have h6 : y - v ∈ U := mU.2 ⟨⟨Submodule.sub_mem _ hy h2, fun x hx => by
      have := h4 _ (sp x hx)
      dsimp only at this
      rw [← col_col Q true x.1, ← h5, E_colcol]; exact this⟩, h4⟩
    have h7 := hTs _ h6 h5
    have h8 : Submodule.span ℝ (T : Set Vs) ≤ Sp Q P := Submodule.span_le.2 hTP
    have h9 := Submodule.add_mem _ (h8 h7) h1
    rwa [sub_add_cancel] at h9

end Sat

end ODDLEM

namespace ODDLEM

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section L6
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {m : ℕ}

/-- the count of a frame -/
noncomputable def ct (N : Finset Q.B) (V : Submodule ℝ Vs) : ℕ := N.card + Module.finrank ℝ (V ⊓ Fq Q : Submodule ℝ Vs)

/-- the frame `(N', V', g')` is above `(N, V, g)` -/
def Ab (N : Finset Q.B) (V : Submodule ℝ Vs) (g : Q.G) (N' : Finset Q.B) (V' : Submodule ℝ Vs) (g' : Q.G) : Prop :=
  N ⊆ N' ∧ V ≤ V' ∧ (∀ y ∈ V, grp Q g' (LL Q y) = grp Q g (LL Q y)) ∧ ∀ j ∈ N, grp Q g' (LL Q (simpleRoot j)) = grp Q g (LL Q (simpleRoot j))

include hχ in
theorem fc_cpf (hm : 1 ≤ m) {h : Finset Lb} (hf : Face Q m true h) (z : Q.G) : fc Q m h z ∈ P1OF.cpfL Q.cs χ m :=
  (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨h, z, hf, rfl⟩

include hχ in
/-- **Lemma 6 in the coded model** -/
theorem lem6 (hm : 1 ≤ m) (ho : Odd m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)}
    (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w)) {h : Finset Lb} {z : Q.G} (hf : Face Q m true h) (hsu : s.biUnion AtomOf.val = fc Q m h z) :
    Fr Q A w (Nh Q m h) (Sp Q (pl Q m h)) z ∧ ct Q (Nh Q m h) (Sp Q (pl Q m h)) = s.card ∧
      ((∀ t ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w), s ⊆ t → s = t) ↔
        ∀ N' V' g', Fr Q A w N' V' g' → Ab Q (Nh Q m h) (Sp Q (pl Q m h)) z N' V' g' → ct Q N' V' ≤ ct Q (Nh Q m h) (Sp Q (pl Q m h))) := by
  have hY := Yf_cx Q hχ hm A
  obtain ⟨u1, u2⟩ := union_stable hs
  rw [hsu] at u1 u2
  obtain ⟨u3, u4⟩ := (mem_Yf Q).1 u1
  have hg := gd_of Q hχ hm ho hf u3 u2
  have hst := gd_stable Q hχ hm (z := z) hg
  have hse : s = os (Tw Q χ m false w) (fc Q m h z) := by
    have := os_eq hY hs (by rw [hsu]; exact hst.2)
    rwa [hsu] at this
  have hfr := fr_of Q hm hf hg u4
  have hc : ct Q (Nh Q m h) (Sp Q (pl Q m h)) = s.card := by rw [hse, count_eq Q hχ hm hf hg]; rfl
  refine ⟨hfr, hc, fun hmax N' V' g' hF hab => ?_, fun hsat t ht hst' => ?_⟩
  · obtain ⟨k, hk⟩ := ho
    obtain ⟨h', r1, r2, r3, r4, r5⟩ := grow Q hk hf hg hF hab.1 hab.2.1
    have hc' : fc Q m h' g' ∈ R3EVEN.cpfmY Q.cs χ m A := (mem_Yf Q).2 ⟨fc_cpf Q hχ hm r1 g', r3⟩
    have hst2 := gd_stable Q hχ hm (z := g') r2
    have hio : ∀ x ∈ h, io Q m z x = io Q m g' x := by
      intro x hx
      unfold io
      congr 2
      rcases hg x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
      · rw [vec_last Q h1, map_neg, map_neg, he, hab.2.2.2 j ((mem_Nh Q).2 ⟨hj, by rw [← he, ← h1]; exact hx⟩)]
      · rw [vec_mid Q ⟨h1, h2⟩, hab.2.2.1 _ (Submodule.subset_span ⟨x, (mem_pl Q).2 ⟨hx, h1, h2⟩, rfl⟩)]
    have hsub : fc Q m h z ⊆ fc Q m h' g' := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      rw [hio x hx]
      exact Finset.mem_image_of_mem _ (r4 hx)
    have hT := os_mem hY hc' hst2.1 hst2.2
    have hsT : s ⊆ os (Tw Q χ m false w) (fc Q m h' g') := by
      rw [hse]; exact Finset.map_subset_map.2 (Finset.image_subset_image hsub)
    have he := hmax _ hT hsT
    have hfe : fc Q m h z = fc Q m h' g' := by
      rw [← hsu, he, os_union hst2.1]
    have hh : h' ⊆ h := by
      intro x hx
      have h1 : io Q m g' x ∈ fc Q m h z := by rw [hfe]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 h1
      rw [← (io_inj Q (hf.1 y hy) (r1.1 x hx) h2).1]; exact hy
    obtain ⟨p1, p2⟩ := r5 hh
    exact add_le_add (Finset.card_le_card p1) (Submodule.finrank_mono p2)
  · by_contra hne
    obtain ⟨c1, c2⟩ := union_stable ht
    obtain ⟨c3, c4⟩ := (mem_Yf Q).1 c1
    obtain ⟨h', z', d1, d2⟩ := (mem_cpfL_d Q m (rl Q hχ) hm _).1 c3
    change t.biUnion AtomOf.val = fc Q m h' z' at d2
    rw [d2] at c1 c2 c3 c4
    have hg' := gd_of Q hχ hm ho d1 c3 c2
    have hte : t = os (Tw Q χ m false w) (fc Q m h' z') := by
      have := os_eq hY ht (by rw [d2]; exact (gd_stable Q hχ hm (z := z') hg').2)
      rwa [d2] at this
    have hsub : fc Q m h z ⊆ fc Q m h' z' := by
      rw [← hsu, ← d2]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hst'
    have hlab : ∀ x ∈ h, x ∈ h' ∧ grp Q z' (LL Q x.1) = grp Q z (LL Q x.1) := by
      intro x hx
      obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem _ hx))
      obtain ⟨h3, h4⟩ := io_inj Q (d1.1 y hy) (hf.1 x hx) h2
      subst h3
      exact ⟨hy, h4⟩
    have h1 := hsat _ _ _ (fr_of Q hm d1 hg' c4) ⟨fun j hj => (mem_Nh Q).2 ⟨((mem_Nh Q).1 hj).1, (hlab _ ((mem_Nh Q).1 hj).2).1⟩,
      Submodule.span_mono (by
        rintro b ⟨x, hx, rfl⟩
        obtain ⟨p1, p2⟩ := (mem_pl Q).1 hx
        exact ⟨x, (mem_pl Q).2 ⟨(hlab x p1).1, p2⟩, rfl⟩), fun y hy => ?_, fun j hj => (hlab _ ((mem_Nh Q).1 hj).2).2⟩
    · rw [hc] at h1
      have h2 : ct Q (Nh Q m h') (Sp Q (pl Q m h')) = t.card := by rw [hte, count_eq Q hχ hm d1 hg']; rfl
      rw [h2] at h1
      exact hne (Finset.eq_of_subset_of_card_le hst' h1)
    · have : Sp Q (pl Q m h) ≤ LinearMap.ker ((grp Q z') ∘ₗ (LL Q) - (grp Q z) ∘ₗ (LL Q)) := Submodule.span_le.2 (by
        rintro b ⟨x, hx, rfl⟩
        change grp Q z' (LL Q x.1) - grp Q z (LL Q x.1) = 0
        rw [(hlab x ((mem_pl Q).1 hx).1).2, sub_self])
      exact sub_eq_zero.1 (this hy)

end L6

end ODDLEM

namespace ODDLEM

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
`N ⊆ J`; `V = Mov(u)` for some `u` below `c_K c_J` in the absolute order; `q V ⊆ V`; the vectors of `V` have coordinate `0` at each `j ∈ N`;
(i) `g⁻¹ w g = c_J` on `λ(V)`; (ii) `w` fixes the points `g λ(-α_j)`, `j ∈ N`; (iii) `g λ(V)` and the `g λ(α_j)`, `j ∈ N`, lie in `Y`. -/
structure IsFrame [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (N : Finset B) (V : Submodule ℝ (B →₀ ℝ)) (g : W) : Prop where
  black : ∀ j ∈ N, χ.colour j = true
  nc : ∃ u, PRINTBR.absOrd cs u (χ.prod false * χ.prod true) ∧ V = PRINTBR.movSp cs u
  stab : ∀ y ∈ V, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) y ∈ V
  zero : ∀ j ∈ N, ∀ y ∈ V, y j = 0
  conj : ∀ y ∈ V, F16.CoxeterSystem.geometricRepresentation cs (g⁻¹ * w * g) (TWU.lamV χ y) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ y)
  fixN : ∀ j ∈ N, F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs g (TWU.lamV χ (-simpleRoot j))) =
    F16.CoxeterSystem.geometricRepresentation cs g (TWU.lamV χ (-simpleRoot j))
  inV : ∀ y ∈ V, F16.CoxeterSystem.geometricRepresentation cs g (TWU.lamV χ y) ∈ R3EVEN.flat M A
  inN : ∀ j ∈ N, F16.CoxeterSystem.geometricRepresentation cs g (TWU.lamV χ (simpleRoot j)) ∈ R3EVEN.flat M A

/-- `|N| + dim V^q`. -/
noncomputable def count [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (N : Finset B) (V : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  N.card + Module.finrank ℝ (V ⊓ PRINTBR.fixSp cs (χ.prod false) : Submodule ℝ (B →₀ ℝ))

/-- `N ⊆ N'`, `V ⊆ V'` and `g' = g r` with `r` the identity on `λ(V)` and on the `λ(α_j)`, `j ∈ N`. -/
def Above {cs : CoxeterSystem M W} (χ : Bicolouring cs) (N : Finset B) (V : Submodule ℝ (B →₀ ℝ)) (g : W) (N' : Finset B) (V' : Submodule ℝ (B →₀ ℝ)) (g' : W) : Prop :=
  N ⊆ N' ∧ V ≤ V' ∧ ∃ r, g' = g * r ∧ (∀ y ∈ V, F16.CoxeterSystem.geometricRepresentation cs r (TWU.lamV χ y) = TWU.lamV χ y) ∧
    ∀ j ∈ N, F16.CoxeterSystem.geometricRepresentation cs r (TWU.lamV χ (simpleRoot j)) = TWU.lamV χ (simpleRoot j)

/-- no frame above it has a larger count. -/
def Saturated [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (N : Finset B) (V : Submodule ℝ (B →₀ ℝ)) (g : W) : Prop :=
  IsFrame χ A w N V g ∧ ∀ N' V' g', IsFrame χ A w N' V' g' → Above χ N V g N' V' g' → count χ N' V' ≤ count χ N V

open Classical in
/-- `N_f`: the `j ∈ J` whose label `-α_j` is in `f`. -/
noncomputable def negJ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : Finset B :=
  Finset.univ.filter fun j => χ.colour j = true ∧ (-simpleRoot j, 1) ∈ f

theorem mem_negJ [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} {j : B} :
    j ∈ negJ χ f ↔ χ.colour j = true ∧ (-simpleRoot j, 1) ∈ f := by
  unfold negJ; simp

/-- `V_f`: the span of the positive roots of the labels of `f`. -/
noncomputable def rootSp (cs : CoxeterSystem M W) (f : Finset ((B →₀ ℝ) × ℕ)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ {b | ∃ a ∈ f, a.1 ∈ positiveRoots cs ∧ b = a.1}

open Classical in
/-- a level one face `T` of positive roots in `V`, stable under `q = c_K`, with `dim V^q` orbits of `q`. -/
def Shadow [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (V : Submodule ℝ (B →₀ ℝ)) (T : Finset (B →₀ ℝ)) : Prop :=
  (T.image fun b => (b, 1)) ∈ P1OF.gammaP χ 1 ∧
    (∀ b ∈ T, b ∈ positiveRoots cs ∧ b ∈ V ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b ∈ T) ∧
    (T.image fun b => ({b, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b} : Finset (B →₀ ℝ))).card =
      Module.finrank ℝ (V ⊓ PRINTBR.fixSp cs (χ.prod false) : Submodule ℝ (B →₀ ℝ))

/-- For every finite irreducible Coxeter system, both colourings, every set `A` of vectors with flat `Y`, every `w`, every odd `m` (level one included)
and every simplex `s` of the orbit complex `K_S(m)` of `S_m w` over `Y`: the union of `s` is a face `[f, g]`; and for each such `f`, `g` the triple `(N_f, V_f, g)` is a frame, its count is the number
of atoms of `s`, and `s` is a facet if and only if this frame is saturated. -/
def LEMMA6 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → ∀ s ∈ R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w,
      (∃ f ∈ P1OF.gammaP χ m, ∃ g, s.biUnion AtomOf.val = P1OF.pf χ f g) ∧
      ∀ f ∈ P1OF.gammaP χ m, ∀ g, s.biUnion AtomOf.val = P1OF.pf χ f g →
        IsFrame χ A w (negJ χ f) (rootSp cs f) g ∧ count χ (negJ χ f) (rootSp cs f) = s.card ∧
        (s ∈ facets (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) ↔ Saturated χ A w (negJ χ f) (rootSp cs f) g)

open Classical in
/-- In the situation of Lemma 6, with `φ(P)` the number of the positive labels of `f` with a `q`-fixed root:
`V_f` has a shadow `T`; and for each shadow `T`: `φ(P) ≤ φ(T)`, with equality if and only if `span T = V_f`; if `span T = V_f` and `s` is a facet, then `[N_f ∪ T, g]` is (the union of) a facet of the
level one complex with as many atoms as `s`. If no root in `V_f` is fixed by `q` and `s` is a facet, then the level one complex has a facet with as many atoms as `s`. -/
def COR8 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → ∀ s ∈ R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w,
      ∀ f ∈ P1OF.gammaP χ m, ∀ g, s.biUnion AtomOf.val = P1OF.pf χ f g →
        (∃ T, Shadow χ (rootSp cs f) T) ∧
        (∀ T, Shadow χ (rootSp cs f) T →
          (f.filter fun a => a.1 ∈ positiveRoots cs ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a.1 = a.1).card ≤
            (T.filter fun b => F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b = b).card ∧
          ((f.filter fun a => a.1 ∈ positiveRoots cs ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a.1 = a.1).card =
            (T.filter fun b => F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b = b).card ↔ Submodule.span ℝ (T : Set (B →₀ ℝ)) = rootSp cs f) ∧
          (Submodule.span ℝ (T : Set (B →₀ ℝ)) = rootSp cs f → s ∈ facets (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) →
            ∃ s1 ∈ facets (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w),
              s1.biUnion AtomOf.val = P1OF.pf χ (T.image (fun b => (b, 1)) ∪ (negJ χ f).image fun j => (-simpleRoot j, 1)) g ∧ s1.card = s.card)) ∧
        ((∀ b ∈ roots cs, b ∈ rootSp cs f → F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b ≠ b) → s ∈ facets (R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w) →
          ∃ s1 ∈ facets (R3EVEN.KG cs χ 1 (R3EVEN.fuS χ 1) A w), s1.card = s.card)

end Defs

section Tr
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

include hχ in
theorem prK : Q.chi.prod true = χ.prod false := by rw [hχ]; exact P1MKB.swapC_prod χ true
include hχ in
theorem prJ : Q.chi.prod false = χ.prod true := by rw [hχ]; exact P1MKB.swapC_prod χ false
include hχ in
theorem colJ (j : Q.B) : χ.colour j = true ↔ Q.chi.colour j ≠ true := by rw [qf_colour Q hχ j]; simp
include hχ in
theorem lam_LL (y : Vs) : TWU.lamV χ y = LL Q y := (L_lam Q hχ y le_rfl).symm
include hχ in
theorem fix_Fq : PRINTBR.fixSp Q.cs (χ.prod false) = Fq Q := by rw [← prK Q hχ]; rfl

include hχ in
theorem count_ct (N : Finset Q.B) (V : Submodule ℝ Vs) : count χ N V = ct Q N V := by unfold count ct; rw [fix_Fq Q hχ]

theorem cJ_LL (y : Vs) : col Q false (LL Q y) = -LL Q (col Q true y) := by
  have h := L_col Q false y
  rw [show (!false) = true from rfl] at h
  have h2 := L_not Q true y
  rw [show (!true) = false from rfl] at h2
  rw [h2, map_neg] at h
  rw [LL_apply, LL_apply, h, neg_neg]

theorem grp_inv (g : Q.G) (v : Vs) : grp Q g⁻¹ (grp Q g v) = v := HXPRINTBR.sg_inv_sg Q.cs g v
theorem grp_inv' (g : Q.G) (v : Vs) : grp Q g (grp Q g⁻¹ v) = v := HXPRINTBR.sg_sg_inv Q.cs g v

include hχ in
theorem frame_iff (A : Set Vs) (w : Q.G) (N : Finset Q.B) (V : Submodule ℝ Vs) (g : Q.G) : IsFrame χ A w N V g ↔ Fr Q A w N V g := by
  have hc : ∀ y, (F16.CoxeterSystem.geometricRepresentation Q.cs (g⁻¹ * w * g) (TWU.lamV χ y) = F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod true) (TWU.lamV χ y)) ↔
      grp Q w (grp Q g (LL Q y)) = -grp Q g (LL Q (col Q true y)) := by
    intro y
    rw [lam_LL Q hχ, ← prJ Q hχ]
    change grp Q (g⁻¹ * w * g) (LL Q y) = col Q false (LL Q y) ↔ _
    rw [cJ_LL, grp_mul, grp_mul]
    constructor
    · intro h
      have := congrArg (grp Q g) h
      rwa [grp_inv', map_neg] at this
    · intro h; rw [h, map_neg, grp_inv]
  have hn : ∀ j, (F16.CoxeterSystem.geometricRepresentation Q.cs w (F16.CoxeterSystem.geometricRepresentation Q.cs g (TWU.lamV χ (-simpleRoot j))) =
      F16.CoxeterSystem.geometricRepresentation Q.cs g (TWU.lamV χ (-simpleRoot j))) ↔ grp Q w (grp Q g (LL Q (simpleRoot j))) = grp Q g (LL Q (simpleRoot j)) := by
    intro j
    rw [lam_LL Q hχ, map_neg, map_neg, map_neg, neg_inj]
    exact Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun j hj => (colJ Q hχ j).1 (h1 j hj), ?_, ?_, h4, fun y hy => (hc y).1 (h5 y hy), fun j hj => (hn j).1 (h6 j hj), fun y hy => ?_, fun j hj => ?_⟩
    · unfold gm; rw [prK Q hχ, prJ Q hχ]; exact h2
    · rw [← prK Q hχ] at h3; exact h3
    · have := h7 y hy; rwa [lam_LL Q hχ] at this
    · have := h8 j hj; rwa [lam_LL Q hχ] at this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun j hj => (colJ Q hχ j).2 (h1 j hj), ?_, ?_, h4, fun y hy => (hc y).2 (h5 y hy), fun j hj => (hn j).2 (h6 j hj), fun y hy => ?_, fun j hj => ?_⟩
    · unfold gm at h2; rwa [prK Q hχ, prJ Q hχ] at h2
    · rw [← prK Q hχ]; exact h3
    · rw [lam_LL Q hχ]; exact h7 y hy
    · rw [lam_LL Q hχ]; exact h8 j hj

include hχ in
theorem above_iff (N : Finset Q.B) (V : Submodule ℝ Vs) (g : Q.G) (N' : Finset Q.B) (V' : Submodule ℝ Vs) (g' : Q.G) : Above χ N V g N' V' g' ↔ Ab Q N V g N' V' g' := by
  unfold Above Ab
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun ⟨h1, h2⟩ => ⟨g⁻¹ * g', by group, fun y hy => ?_, fun j hj => ?_⟩⟩
  · rintro ⟨r, rfl, h1, h2⟩
    refine ⟨fun y hy => ?_, fun j hj => ?_⟩
    · have := h1 y hy
      rw [lam_LL Q hχ] at this
      rw [grp_mul]; exact congrArg _ this
    · have := h2 j hj
      rw [lam_LL Q hχ] at this
      rw [grp_mul]; exact congrArg _ this
  · rw [lam_LL Q hχ]
    change grp Q (g⁻¹ * g') _ = _
    rw [grp_mul, h1 y hy, grp_inv]
  · rw [lam_LL Q hχ]
    change grp Q (g⁻¹ * g') _ = _
    rw [grp_mul, h2 j hj, grp_inv]

include hχ in
theorem sat_iff (A : Set Vs) (w : Q.G) (N : Finset Q.B) (V : Submodule ℝ Vs) (g : Q.G) : Saturated χ A w N V g ↔
    Fr Q A w N V g ∧ ∀ N' V' g', Fr Q A w N' V' g' → Ab Q N V g N' V' g' → ct Q N' V' ≤ ct Q N V := by
  unfold Saturated
  simp only [frame_iff Q hχ, above_iff Q hχ, count_ct Q hχ]

variable {m : ℕ}

include hχ in
/-- the coded face of a face of the cluster complex -/
theorem coded (hm : 1 ≤ m) {f : Finset Lb} (hf : f ∈ P1OF.gammaP χ m) (g : Q.G) : ∃ h, Face Q m true h ∧ P1OF.pf χ f g = fc Q m h g ∧ negJ χ f = Nh Q m h ∧
    rootSp Q.cs f = Sp Q (pl Q m h) ∧ ∀ x : Lb, x ∈ pl Q m h ↔ x ∈ f ∧ IsPosRoot Q x.1 := by
  classical
  rw [gammaP_eq Q hχ] at hf
  obtain ⟨h1, h2⟩ := (P1MK.mem_gamma Q m hm).1 hf
  have hc : ∀ a ∈ f, Cod Q m a (code Q m a) := fun a ha => (P1MK.mem_labels Q m hm).1 (h1 a ha)
  have hpl : ∀ x : Lb, x ∈ pl Q m (f.image (code Q m)) ↔ x ∈ f ∧ IsPosRoot Q x.1 := by
    intro x
    rw [mem_pl, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, he⟩, h3, h4⟩
      rcases hc a ha with ⟨p1, p2, p3, p4⟩ | ⟨i, hi, p1, p2⟩ | ⟨j, hj, p1, p2⟩
      · rw [← he, p4]; exact ⟨ha, p1⟩
      · rw [← he, p2] at h3; dsimp only at h3; omega
      · rw [← he, p2] at h4; dsimp only at h4; omega
    · rintro ⟨hx, hp⟩
      rcases hc x hx with ⟨p1, p2, p3, p4⟩ | ⟨i, hi, p1, p2⟩ | ⟨j, hj, p1, p2⟩
      · exact ⟨⟨x, hx, p4⟩, p2, p3⟩
      · rw [p1] at hp; exact absurd hp (neg_not_pos Q i)
      · rw [p1] at hp; exact absurd hp (neg_not_pos Q j)
  refine ⟨f.image (code Q m), h2, ?_, ?_, ?_, hpl⟩
  · unfold P1OF.pf fc io
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    have h3 := hc a ha
    rw [Function.comp_apply]
    unfold cv
    rw [vec_code Q hχ hm (cod_lab Q m h3), cod_icode Q m h3]
    rfl
  · ext j
    rw [mem_Nh, mem_negJ, colJ Q hχ, Finset.mem_image]
    refine and_congr_right fun hj => ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
    · exact cod_code Q m (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))
    · rintro ⟨a, ha, he⟩
      rcases hc a ha with ⟨p1, p2, p3, p4⟩ | ⟨i, hi, p1, p2⟩ | ⟨j', hj', p1, p2⟩
      · rw [he] at p4; rw [← p4] at p3; dsimp only at p3; omega
      · rw [he] at p2; have := congrArg Prod.snd p2; dsimp only at this; omega
      · rw [he] at p2
        have := simple_inj Q (congrArg Prod.fst p2)
        rw [this, ← p1]; exact ha
  · unfold rootSp Sp
    congr 1
    ext b
    constructor
    · rintro ⟨a, ha, h3, h4⟩; exact ⟨a, (hpl a).2 ⟨ha, h3⟩, h4⟩
    · rintro ⟨a, ha, h4⟩; exact ⟨a, ((hpl a).1 ha).1, ((hpl a).1 ha).2, h4⟩

theorem facets_iff {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s : Finset V} (hs : s ∈ K) : s ∈ facets K ↔ ∀ t ∈ K, s ⊆ t → s = t := by
  unfold facets; rw [Finset.mem_filter]; exact and_iff_right hs

include hχ in
theorem lemma6 (A : Set Vs) (w : Q.G) (ho : Odd m) {s : Finset (AtomOf Vx)} (hs : s ∈ R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) :
    (∃ f ∈ P1OF.gammaP χ m, ∃ g, s.biUnion AtomOf.val = P1OF.pf χ f g) ∧
      ∀ f ∈ P1OF.gammaP χ m, ∀ g, s.biUnion AtomOf.val = P1OF.pf χ f g →
        IsFrame χ A w (negJ χ f) (rootSp Q.cs f) g ∧ count χ (negJ χ f) (rootSp Q.cs f) = s.card ∧
        (s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) ↔ Saturated χ A w (negJ χ f) (rootSp Q.cs f) g) := by
  have hm : 1 ≤ m := ho.pos
  refine ⟨?_, fun f hf g hu => ?_⟩
  · have h1 := ((mem_Yf Q).1 (union_stable (T := Tw Q χ m false w) hs).1).1
    let _ : Fintype Q.G := Fintype.ofFinite Q.G
    unfold P1OF.cpfL at h1
    obtain ⟨p, hp, he⟩ := Finset.mem_image.1 h1
    exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, he.symm⟩
  · obtain ⟨h, h1, h2, h3, h4, -⟩ := coded Q hχ hm hf g
    obtain ⟨r1, r2, r3⟩ := lem6 Q hχ hm ho A w hs h1 (hu.trans h2)
    rw [h3, h4, frame_iff Q hχ, count_ct Q hχ, sat_iff Q hχ, facets_iff hs]
    exact ⟨r1, r2, r3.trans (and_iff_right r1).symm⟩

end Tr

theorem unitProof_LEMMA6 : LEMMA6 := by
  intro B W _ _ M _ _ cs hirr χ A w m ho s hs
  convert lemma6 (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w ho (s := s) (by convert hs)

end ODDLEM

namespace ODDLEM

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section C8
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {m : ℕ}

theorem tau_card (D : Finset Lb) (ht : ∀ x ∈ D, tau Q m x ∈ D ∧ tau Q m (tau Q m x) = x) :
    2 * (D.image (cl Q m)).card = D.card + (D.filter fun x => tau Q m x = x).card := by
  classical
  have h1 : D.card = ∑ A ∈ D.image (cl Q m), (D.filter fun y => cl Q m y = A).card := Finset.card_eq_sum_card_image _ _
  have h2 : (D.filter fun x => tau Q m x = x).card = ∑ A ∈ D.image (cl Q m), ((D.filter fun x => tau Q m x = x).filter fun y => cl Q m y = A).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
  rw [h1, h2, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hA
  obtain ⟨t1, t2⟩ := ht x hx
  have h3 : ∀ y, cl Q m y = cl Q m x → y = x ∨ y = tau Q m x := fun y h => by
    have : y ∈ cl Q m x := by rw [← h]; unfold cl; simp
    unfold cl at this
    simpa using this
  have h4 : cl Q m (tau Q m x) = cl Q m x := by unfold cl; rw [t2, Finset.pair_comm]
  by_cases h : tau Q m x = x
  · have e1 : (D.filter fun y => cl Q m y = cl Q m x) = {x} := by
      ext y; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h5 => (h3 y h5.2).elim id fun h6 => h6.trans h, fun h5 => by rw [h5]; exact ⟨hx, rfl⟩⟩
    have e2 : ((D.filter fun x => tau Q m x = x).filter fun y => cl Q m y = cl Q m x) = {x} := by
      ext y; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h5 => (h3 y h5.2).elim id fun h6 => h6.trans h, fun h5 => by rw [h5]; exact ⟨⟨hx, h⟩, rfl⟩⟩
    rw [e1, e2, Finset.card_singleton]
  · have e1 : (D.filter fun y => cl Q m y = cl Q m x) = {x, tau Q m x} := by
      ext y; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h5 => h3 y h5.2, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨hx, rfl⟩
      · exact ⟨t1, h4⟩
    have e2 : ((D.filter fun x => tau Q m x = x).filter fun y => cl Q m y = cl Q m x) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y hy h5 => ?_
      have h6 := (Finset.mem_filter.1 hy).2
      rcases h3 y h5 with rfl | rfl
      · exact h h6
      · rw [t2] at h6; exact h h6.symm
    rw [e1, e2, Finset.card_pair (Ne.symm h), Finset.card_empty]

/-- the number of fixed roots, from the dimensions -/
theorem phi_eq (D : Finset Lb) (hD : Module.finrank ℝ (Sp Q D) = D.card) (ht : ∀ x ∈ D, tau Q m x ∈ D ∧ tau Q m (tau Q m x) = x ∧ (tau Q m x).1 = col Q true x.1) :
    2 * Module.finrank ℝ (Sp Q D ⊓ Fq Q : Submodule ℝ Vs) = Module.finrank ℝ (Sp Q D) + (D.filter fun x => col Q true x.1 = x.1).card := by
  rw [orb_count Q (m := m) D hD ht, tau_card Q D fun x hx => ⟨(ht x hx).1, (ht x hx).2.1⟩, hD]
  congr 2
  refine Finset.filter_congr fun x hx => ?_
  rw [← (ht x hx).2.2]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact congrArg Subtype.val ((sp_ind Q D hD).injective (a₁ := ⟨_, (ht x hx).1⟩) (a₂ := ⟨x, hx⟩) h)

include hχ in
theorem pl_facts (hm : 1 ≤ m) {w z : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hh : ∀ x ∈ h, Gd Q m w z h x) :
    Module.finrank ℝ (Sp Q (pl Q m h)) = (pl Q m h).card ∧ ∀ x ∈ pl Q m h, tau Q m x ∈ pl Q m h ∧ tau Q m (tau Q m x) = x ∧ (tau Q m x).1 = col Q true x.1 := by
  have hp : ∀ x ∈ pl Q m h, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ tau Q m x = (col Q true x.1, m + 1 - x.2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hh x h1 with ⟨h4, -⟩ | ⟨-, -, h4, -⟩
    · omega
    · exact ⟨h4, h2, h3, if_neg (by omega)⟩
  obtain ⟨-, -, -, hfr⟩ := frame_mov Q (pl Q m h) (fun x hx => (hp x hx).1.1) (face_ord Q hf (Finset.filter_subset _ _) fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩)
  refine ⟨hfr, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp x hx
  obtain ⟨-, h5, h6⟩ := Tw_io Q hχ hm hh ((mem_pl Q).1 hx).1
  exact ⟨(mem_pl Q).2 ⟨h5, by rw [h4]; dsimp only; omega⟩, h6, by rw [h4]⟩

/-- the labels of a set of roots at level one -/
noncomputable def on (T : Finset Vs) : Finset Lb := T.image fun b => (b, 1)

theorem mem_on {T : Finset Vs} {x : Lb} : x ∈ on Q T ↔ x.1 ∈ T ∧ x.2 = 1 := by
  unfold on; rw [Finset.mem_image]
  refine ⟨?_, fun h => ⟨x.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  rintro ⟨b, hb, rfl⟩; exact ⟨hb, rfl⟩

theorem on_face {T : Finset Vs} (h : Gc Q T) : Face Q 1 true (on Q T) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_on Q).1 hx
    exact Or.inl ⟨h.1 _ h1, by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := (mem_on Q).1 hx
    obtain ⟨h3, h4⟩ := (mem_on Q).1 hy
    have hne' : x.1 ≠ y.1 := fun h => hne (Prod.ext h (h2.trans h4.symm))
    exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨h.2 _ h1 _ h3 hne', h.2 _ h3 _ h1 hne'.symm⟩⟩

theorem on_sp (T : Finset Vs) : Sp Q (on Q T) = Submodule.span ℝ (T : Set Vs) := by
  unfold Sp; congr 1; ext b
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ((mem_on Q).1 hx).1
  · intro hb; exact ⟨(b, 1), (mem_on Q).2 ⟨hb, rfl⟩, rfl⟩

include hχ in
theorem on_gamma {T : Finset Vs} (hp : ∀ b ∈ T, IsPosRoot Q b) : on Q T ∈ P1OF.gammaP χ 1 ↔ Gc Q T := by
  classical
  rw [gammaP_eq Q hχ, ← gc_gamma Q hp, P1MK.gamma_one, Finset.mem_image]
  have hinj : Function.Injective fun b : Vs => (b, 1) := fun a b h => congrArg Prod.fst h
  constructor
  · rintro ⟨g, hg, he⟩
    have : on Q g = on Q T := by rw [← he]; unfold on; congr
    rwa [← Finset.image_injective hinj this]
  · intro h; exact ⟨T, h, by unfold on; congr⟩

theorem on_facts {T : Finset Vs} (h : Gc Q T) (hq : ∀ b ∈ T, col Q true b ∈ T) :
    Module.finrank ℝ (Sp Q (on Q T)) = (on Q T).card ∧ (∀ x ∈ on Q T, tau Q 1 x ∈ on Q T ∧ tau Q 1 (tau Q 1 x) = x ∧ (tau Q 1 x).1 = col Q true x.1) := by
  obtain ⟨-, -, -, hfr⟩ := frame_mov Q (on Q T) (fun x hx => (h.1 _ ((mem_on Q).1 hx).1).1)
    (face_ord Q (on_face Q h) (Finset.Subset.refl _) fun x hx => ⟨h.1 _ ((mem_on Q).1 hx).1, ((mem_on Q).1 hx).2.ge⟩)
  refine ⟨hfr, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_on Q).1 hx
  have ht : ∀ b : Vs, tau Q 1 (b, 1) = (col Q true b, 1) := fun b => if_neg (by dsimp only; omega)
  have hx' : x = (x.1, 1) := Prod.ext rfl h2
  rw [hx', ht, ht, col_col]
  exact ⟨(mem_on Q).2 ⟨hq _ h1, rfl⟩, rfl, rfl⟩

open Classical in
theorem on_orb {T : Finset Vs} (h : Gc Q T) (hq : ∀ b ∈ T, col Q true b ∈ T) :
    (T.image fun b => ({b, col Q true b} : Finset Vs)).card = Module.finrank ℝ (Submodule.span ℝ (T : Set Vs) ⊓ Fq Q : Submodule ℝ Vs) := by
  obtain ⟨h1, h2⟩ := on_facts Q h hq
  rw [← on_sp, orb_count Q (m := 1) (on Q T) h1 h2]
  unfold on
  rw [Finset.image_image]
  have ht : ∀ b : Vs, tau Q 1 (b, 1) = (col Q true b, 1) := fun b => if_neg (by dsimp only; omega)
  have hinj : Function.Injective fun b : Vs => (b, 1) := fun a b h => congrArg Prod.fst h
  have e : ∀ b, (cl Q 1 ∘ fun b : Vs => (b, 1)) b = ({b, col Q true b} : Finset Vs).image fun b => (b, 1) := fun b => by
    rw [Function.comp_apply]; unfold cl; rw [ht, Finset.image_insert, Finset.image_singleton]
  refine le_antisymm (card_img T _ _ fun x _ y _ he => ?_) (card_img T _ _ fun x _ y _ he => ?_)
  · rw [e, e] at he
    exact Finset.image_injective hinj he
  · rw [e, e]
    exact congrArg (Finset.image fun b => (b, 1)) he

theorem on_fil (T : Finset Vs) : ((on Q T).filter fun x => col Q true x.1 = x.1).card = (T.filter fun b => col Q true b = b).card := by
  unfold on
  rw [Finset.filter_image, Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h]

include hχ in
theorem pf_fc (hm : 1 ≤ m) {h : Finset Lb} (hh : ∀ x ∈ h, Lab Q m true x) (z : Q.G) : P1OF.pf χ (h.image (icode Q m)) z = fc Q m h z := by
  unfold P1OF.pf fc io
  rw [Finset.image_image]
  refine Finset.image_congr fun x hx => ?_
  rw [Function.comp_apply]
  unfold cv
  rw [vec_code Q hχ hm (hh x hx)]
  rfl

include hχ in
/-- the facet clause: a shadow that spans `V` gives a facet at level one -/
theorem down (hm : 1 ≤ m) (ho : Odd m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w))
    {h : Finset Lb} {g : Q.G} (hf : Face Q m true h) (hsu : s.biUnion AtomOf.val = fc Q m h g)
    (hmax : ∀ t ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w), s ⊆ t → s = t)
    {T : Finset Vs} (hT : Gc Q T) (hq : ∀ b ∈ T, col Q true b ∈ T) (hsp : Submodule.span ℝ (T : Set Vs) = Sp Q (pl Q m h)) :
    ∃ s1 ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w), (∀ t ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w), s1 ⊆ t → s1 = t) ∧
      s1.biUnion AtomOf.val = fc Q 1 (lb Q 1 (on Q T) (Nh Q m h)) g ∧ s1.card = s.card := by
  obtain ⟨r1, r2, r3⟩ := lem6 Q hχ hm ho A w hs hf hsu
  have hsat := r3.1 hmax
  obtain ⟨p1, p2, p3⟩ := face_of Q (m := 1) le_rfl r1 (D := on Q T) (fun x hx => by
    obtain ⟨h1, h2⟩ := (mem_on Q).1 hx
    exact ⟨hT.1 _ h1, h2.ge, h2.le, by rw [← hsp]; exact Submodule.subset_span h1, (mem_on Q).2 ⟨hq _ h1, by dsimp only; omega⟩⟩) (on_face Q hT).2
  have hc := (mem_Yf Q).2 ⟨fc_cpf Q hχ le_rfl p1 g, p3⟩
  have hst := gd_stable Q hχ le_rfl (z := g) p2
  have hu := os_union hst.1
  have hs1 := os_mem (Yf_cx Q hχ le_rfl A) hc hst.1 hst.2
  obtain ⟨q1, q2, q3⟩ := lem6 Q hχ le_rfl odd_one A w hs1 p1 hu
  have e1 : Nh Q 1 (lb Q 1 (on Q T) (Nh Q m h)) = Nh Q m h := by
    ext j
    rw [mem_Nh, mem_lb]
    constructor
    · rintro ⟨h1, h2 | ⟨j', h2, h3⟩⟩
      · have := ((mem_on Q).1 h2).2; dsimp only at this; omega
      · rw [← simple_inj Q (congrArg Prod.fst h3)]; exact h2
    · intro h1; exact ⟨((mem_Nh Q).1 h1).1, Or.inr ⟨j, h1, rfl⟩⟩
  have e2 : pl Q 1 (lb Q 1 (on Q T) (Nh Q m h)) = on Q T := by
    ext x
    rw [mem_pl, mem_lb]
    constructor
    · rintro ⟨h1 | ⟨j, h1, rfl⟩, h2, h3⟩
      · exact h1
      · dsimp only at h3; omega
    · intro h1; exact ⟨Or.inl h1, ((mem_on Q).1 h1).2.ge, ((mem_on Q).1 h1).2.le⟩
  rw [e1, e2, on_sp, hsp] at q2 q3
  exact ⟨_, hs1, q3.2 hsat, hu, q2.symm.trans r2⟩

include hχ in
open Classical in
theorem cor8 (A : Set Vs) (w : Q.G) (ho : Odd m) {s : Finset (AtomOf Vx)} (hs : s ∈ R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) (f : Finset Lb) (hf : f ∈ P1OF.gammaP χ m) (g : Q.G)
    (hu : s.biUnion AtomOf.val = P1OF.pf χ f g) :
    (∃ T, Shadow χ (rootSp Q.cs f) T) ∧
      (∀ T, Shadow χ (rootSp Q.cs f) T →
        (f.filter fun a => a.1 ∈ positiveRoots Q.cs ∧ F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) a.1 = a.1).card ≤
          (T.filter fun b => F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = b).card ∧
        ((f.filter fun a => a.1 ∈ positiveRoots Q.cs ∧ F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) a.1 = a.1).card =
          (T.filter fun b => F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = b).card ↔ Submodule.span ℝ (T : Set Vs) = rootSp Q.cs f) ∧
        (Submodule.span ℝ (T : Set Vs) = rootSp Q.cs f → s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) →
          ∃ s1 ∈ facets (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w),
            s1.biUnion AtomOf.val = P1OF.pf χ (T.image (fun b => (b, 1)) ∪ (negJ χ f).image fun j => (-simpleRoot j, 1)) g ∧ s1.card = s.card)) ∧
      ((∀ b ∈ roots Q.cs, b ∈ rootSp Q.cs f → F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b ≠ b) → s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) →
        ∃ s1 ∈ facets (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w), s1.card = s.card) := by
  have hm : 1 ≤ m := ho.pos
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := coded Q hχ hm hf g
  have hu' := hu.trans h2
  have hs' : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w) := hs
  obtain ⟨r1, r2, r3⟩ := lem6 Q hχ hm ho A w hs' h1 hu'
  obtain ⟨u1, u2⟩ := union_stable hs'
  rw [hu'] at u1 u2
  have hg := gd_of Q hχ hm ho h1 ((mem_Yf Q).1 u1).1 u2
  obtain ⟨v1, v2⟩ := pl_facts Q hχ hm h1 hg
  have hqK : ∀ b : Vs, F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = col Q true b := fun b => by rw [← prK Q hχ]; rfl
  have hphi := phi_eq Q (m := m) _ v1 v2
  have hfil : (f.filter fun a => a.1 ∈ positiveRoots Q.cs ∧ F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) a.1 = a.1).card = ((pl Q m h).filter fun x => col Q true x.1 = x.1).card := by
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, h5, hqK]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have hsh : ∀ T, Shadow χ (rootSp Q.cs f) T ↔ Gc Q T ∧ (∀ b ∈ T, b ∈ Sp Q (pl Q m h) ∧ col Q true b ∈ T) ∧
      Module.finrank ℝ (Submodule.span ℝ (T : Set Vs) ⊓ Fq Q : Submodule ℝ Vs) = Module.finrank ℝ (Sp Q (pl Q m h) ⊓ Fq Q : Submodule ℝ Vs) := by
    intro T
    unfold Shadow
    rw [h4, fix_Fq Q hχ]
    simp only [hqK]
    constructor
    · rintro ⟨c1, c2, c3⟩
      have c4 : Gc Q T := (on_gamma Q hχ fun b hb => (c2 b hb).1).1 (by unfold on; convert c1)
      refine ⟨c4, fun b hb => (c2 b hb).2, ?_⟩
      rw [← on_orb Q c4 fun b hb => (c2 b hb).2.2]
      convert c3
    · rintro ⟨c1, c2, c3⟩
      refine ⟨?_, fun b hb => ⟨c1.1 b hb, c2 b hb⟩, ?_⟩
      · have := (on_gamma Q hχ c1.1).2 c1
        unfold on at this
        convert this
      · rw [← c3]
        convert on_orb Q c1 fun b hb => (c2 b hb).2
  have hex : ∃ T, Shadow χ (rootSp Q.cs f) T := by
    obtain ⟨u, hu1, hu2⟩ := r1.nc
    obtain ⟨T, c1, -, c3, c4, c5⟩ := extend Q (U := Sp Q (pl Q m h)) (hu2 ▸ nc_mov Q hu1) (X := ∅) ⟨by simp, by simp⟩ (by simp) (by simp) r1.stab
    have e : Submodule.span ℝ (T : Set Vs) ⊓ Fq Q = Sp Q (pl Q m h) ⊓ Fq Q := by
      refine le_antisymm (inf_le_inf_right _ (Submodule.span_le.2 c3)) ?_
      rintro y ⟨y1, y2⟩
      exact ⟨c5 y y1 ((mem_Fq Q).1 y2), y2⟩
    exact ⟨T, (hsh T).2 ⟨c1, fun b hb => ⟨c3 b hb, c4 b hb⟩, by rw [e]⟩⟩
  have main : ∀ T, Shadow χ (rootSp Q.cs f) T →
        (f.filter fun a => a.1 ∈ positiveRoots Q.cs ∧ F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) a.1 = a.1).card ≤
          (T.filter fun b => F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = b).card ∧
        ((f.filter fun a => a.1 ∈ positiveRoots Q.cs ∧ F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) a.1 = a.1).card =
          (T.filter fun b => F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = b).card ↔ Submodule.span ℝ (T : Set Vs) = rootSp Q.cs f) ∧
        (Submodule.span ℝ (T : Set Vs) = rootSp Q.cs f → s ∈ facets (R3EVEN.KG Q.cs χ m (R3EVEN.fuS χ m) A w) →
          ∃ s1 ∈ facets (R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w),
            s1.biUnion AtomOf.val = P1OF.pf χ (T.image (fun b => (b, 1)) ∪ (negJ χ f).image fun j => (-simpleRoot j, 1)) g ∧ s1.card = s.card) := by
    intro T hT
    obtain ⟨c1, c2, c3⟩ := (hsh T).1 hT
    have c4 : ∀ b ∈ T, col Q true b ∈ T := fun b hb => (c2 b hb).2
    obtain ⟨d1, d2⟩ := on_facts Q c1 c4
    have hphi1 := phi_eq Q (m := 1) _ d1 d2
    rw [on_sp, on_fil, c3] at hphi1
    have hle : Submodule.span ℝ (T : Set Vs) ≤ Sp Q (pl Q m h) := Submodule.span_le.2 fun b hb => (c2 b hb).1
    have hfT : (T.filter fun b => F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = b).card = (T.filter fun b => col Q true b = b).card := by
      congr 1
      ext b; rw [Finset.mem_filter, Finset.mem_filter, hqK]
    have hmono := Submodule.finrank_mono hle
    rw [hfil, hfT, h4]
    refine ⟨by omega, ⟨fun he => Submodule.eq_of_le_of_finrank_le hle (by omega), fun he => ?_⟩, fun he hfa => ?_⟩
    · have := congrArg (fun U : Submodule ℝ Vs => Module.finrank ℝ U) he
      omega
    · obtain ⟨s1, k1, k2, k3, k4⟩ := down Q hχ hm ho A w hs' h1 hu' ((facets_iff hs).1 hfa) c1 c4 he
      refine ⟨s1, (facets_iff (K := R3EVEN.KG Q.cs χ 1 (R3EVEN.fuS χ 1) A w) k1).2 k2, k3.trans ?_, k4⟩
      have hl : ∀ x ∈ lb Q 1 (on Q T) (Nh Q m h), Lab Q 1 true x := by
        intro x hx
        rcases (mem_lb Q).1 hx with hx | ⟨j, hj, rfl⟩
        · exact (on_face Q c1).1 x hx
        · exact Or.inr (Or.inr ⟨rfl, j, ((mem_Nh Q).1 hj).1, rfl⟩)
      rw [← pf_fc Q hχ le_rfl hl g, h3]
      congr 1
      ext x
      rw [Finset.mem_image, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      have i1 : ∀ b : Vs, icode Q 1 (b, 1) = (b, 1) := fun b => if_pos ⟨le_rfl, le_rfl⟩
      have i2 : ∀ b : Vs, icode Q 1 (b, 1 + 1) = (-b, 1) := fun b => if_neg (by dsimp only; omega)
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases (mem_lb Q).1 hy with hy | ⟨j, hj, rfl⟩
        · obtain ⟨y1, y2⟩ := (mem_on Q).1 hy
          have : y = (y.1, 1) := Prod.ext rfl y2
          rw [this, i1]
          exact Or.inl ⟨y.1, y1, rfl⟩
        · rw [i2]; exact Or.inr ⟨j, hj, rfl⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨(b, 1), (mem_lb Q).2 (Or.inl ((mem_on Q).2 ⟨hb, rfl⟩)), i1 b⟩
        · exact ⟨(simpleRoot j, 1 + 1), (mem_lb Q).2 (Or.inr ⟨j, hj, rfl⟩), i2 _⟩
  refine ⟨hex, main, fun hno hfa => ?_⟩
  obtain ⟨T, hT⟩ := hex
  obtain ⟨m1, m2, m3⟩ := main T hT
  have hz : (T.filter fun b => F16.CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b = b).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb
    exact hno b (hT.2.1 b hb).1.1 (hT.2.1 b hb).2.1
  obtain ⟨s1, k1, -, k3⟩ := m3 (m2.1 (by omega)) hfa
  exact ⟨s1, k1, k3⟩

end C8

theorem unitProof_COR8 : COR8 := by
  intro B W _ _ M _ _ cs hirr χ A w m ho s hs f hf g hu
  convert cor8 (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w ho (s := s) (by convert hs) f hf g (by convert hu)

def UNIT_ODDLEM : Prop := P1ODD ∧ LEMMA6 ∧ COR8

theorem unitProof_ODDLEM : UNIT_ODDLEM := ⟨unitProof_P1ODD, unitProof_LEMMA6, unitProof_COR8⟩

end ODDLEM
