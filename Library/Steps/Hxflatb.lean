/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Hxfussb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FLAT

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- the faces of `CPF^(m)(W)` all of whose points `p` lie in
`E_L = {x : (α_i, x) = 0 for every i ∈ L}`, `( , )` the canonical form of the geometric representation and `α_i` the simple roots. -/
noncomputable def flatPart [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (L : Finset B) : Finset (Finset (FussVtx B)) :=
  (cpfM cs χ m).filter fun s => ∀ v ∈ s, ∀ i ∈ L, F16.CoxeterMatrix.geometricForm M (simpleRoot i) v.pt = 0

end Defs

/-- for every finite irreducible Coxeter system with `n` nodes, every colouring `χ` of its nodes by two classes of pairwise commuting simple reflections,
every `m ≥ 1` and every set `L` of nodes, the part `K_L` of the Fuss complex `CPF^(m)(W)` in the standard flat `E_L` is pure and shellable, and its facets have `n - |L|` vertices. -/
def FLAT_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ L : Finset B,
      SHL.Shellable (flatPart cs χ m L) ∧ dim (flatPart cs χ m L) + 1 = (Fintype.card B : ℤ) - L.card

def UNIT_FLAT : Prop := FLAT_A

end FLAT

namespace FLAT

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- the faces of `CPF^(m)(W)` all of whose points `p` are fixed by `w` (lie in `Fix(w)`). -/
noncomputable def rowPart [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (w : W) : Finset (Finset (FussVtx B)) :=
  (cpfM cs χ m).filter fun s => ∀ v ∈ s, F16.CoxeterSystem.geometricRepresentation cs w v.pt = v.pt

end Defs

/-- for every finite irreducible Coxeter system, every colouring `χ` of its nodes by two classes of pairwise commuting simple reflections,
every `m ≥ 1` and every `w ∈ W`, the part `K(1, w)` of the Fuss complex `CPF^(m)(W)` in the fixed space `Fix(w)` is pure and shellable, and its facets have
`dim Fix(w)` vertices. -/
def FLAT_ID : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ w : W,
      SHL.Shellable (rowPart cs χ m w) ∧
        dim (rowPart cs χ m w) + 1 = (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) : ℤ)

def UNIT_FLATID : Prop := FLAT_ID

end FLAT

namespace HXFLAT

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. The flat, the shortest element of a coset, the dimension bound -/

section Flat

variable (Q : CoxFactor)

/-- The points `z y_a`, `a ∈ f`, lie in the standard flat `E_L`. -/
def InFlat (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (L : Finset Q.B) (z : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
  ∀ a ∈ f, ∀ i ∈ L, bf Q (simpleRoot i) (grp Q z (y a)) = 0

/-- `z` keeps the positive roots orthogonal to the vectors of `f` positive (`z` is the shortest element of `z W_f`). -/
def Keeps (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (z : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
  ∀ r ∈ RP Q (y '' (↑f : Set ((Q.B →₀ ℝ) × ℕ))), IsPosRoot Q r → IsPosRoot Q (grp Q z r)

/-- Every face has a wall root at each of its labels. -/
def WallSys (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) : Prop :=
  ∀ f ∈ G, ∀ x ∈ f, ∃ g, IsPosRoot Q g ∧ (∀ a ∈ f, a ≠ x → bf Q g (y a) = 0) ∧ bf Q g (y x) ≠ 0

/-- The key property of `KeySys` for a given key. -/
def KeyP (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) : Prop :=
  ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ f, f ⊆ C →
      (∀ x ∈ C, x ∉ f → ∀ C' ∈ G, C'.card = Fintype.card Q.B → C.erase x ⊆ C' → ky C ≤ ky C') →
      (∀ D ∈ G, D.card = Fintype.card Q.B → f ⊆ D → D ≠ C → ky C < ky D) ∧
      ∀ r, IsPosRoot Q r → (∀ a ∈ f, bf Q r (y a) = 0) → ∃ (c : (Q.B →₀ ℝ) × ℕ → ℝ) (g : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)),
        (∀ x ∈ C, x ∉ f → 0 ≤ c x ∧ IsPosRoot Q (g x) ∧ ∀ a ∈ C, a ≠ x → bf Q (g x) (y a) = 0) ∧ r = ∑ x ∈ C.filter (fun x => x ∉ f), c x • g x

/-- The least key of a facet over `f`. -/
noncomputable def kyL (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : ℕ :=
  sInf (ky '' {D | D ∈ G ∧ D.card = Fintype.card Q.B ∧ f ⊆ D})

variable {Q}

theorem kyL_le {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} {f D : Finset ((Q.B →₀ ℝ) × ℕ)}
    (hD : D ∈ G) (hc : D.card = Fintype.card Q.B) (hf : f ⊆ D) : kyL Q G ky f ≤ ky D :=
  Nat.sInf_le ⟨D, ⟨hD, hc, hf⟩, rfl⟩

theorem kyL_mem {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} {f : Finset ((Q.B →₀ ℝ) × ℕ)}
    (h : ∃ D ∈ G, D.card = Fintype.card Q.B ∧ f ⊆ D) : ∃ D ∈ G, D.card = Fintype.card Q.B ∧ f ⊆ D ∧ ky D = kyL Q G ky f := by
  obtain ⟨D, hD, hc, hf⟩ := h
  obtain ⟨E, ⟨hE, hEc, hEf⟩, he⟩ := Nat.sInf_mem (s := ky '' {D | D ∈ G ∧ D.card = Fintype.card Q.B ∧ f ⊆ D}) ⟨_, D, ⟨hD, hc, hf⟩, rfl⟩
  exact ⟨E, hE, hEc, hEf, he⟩

theorem kyL_mono {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} {f f' : Finset ((Q.B →₀ ℝ) × ℕ)}
    (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) (hf' : f' ∈ G) (h : f ⊆ f') : kyL Q G ky f ≤ kyL Q G ky f' := by
  obtain ⟨D, hD, hc, hfD, he⟩ := kyL_mem (ky := ky) (hpure f' hf')
  rw [← he]
  exact kyL_le hD hc (h.trans hfD)

theorem keeps_mono {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {z : Q.G} {g f : Finset ((Q.B →₀ ℝ) × ℕ)} (h : g ⊆ f) (hk : Keeps Q y z g) :
    Keeps Q y z f := fun r hr hp => hk r ⟨hr.1, fun x hx => by
  obtain ⟨a, ha, rfl⟩ := hx
  exact hr.2 _ ⟨a, h ha, rfl⟩⟩ hp

theorem grp_inv_cancel (u : Q.G) (v : Q.B →₀ ℝ) : grp Q u (grp Q u⁻¹ v) = v :=
  geometricRepresentation_apply_inv_apply Q.cs u v

theorem grp_cancel_inv (u : Q.G) (v : Q.B →₀ ℝ) : grp Q u⁻¹ (grp Q u v) = v :=
  geometricRepresentation_inv_apply_apply Q.cs u v

/-- The shortest element of the coset of `z` for the stabiliser of `X` keeps the positive roots orthogonal to `X` positive. -/
theorem shortest (X : Set (Q.B →₀ ℝ)) (z : Q.G) : ∃ u : Q.G, (∀ x ∈ X, grp Q u x = grp Q z x) ∧
    (∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q u r)) ∧ ∀ u', (∀ x ∈ X, grp Q u' x = grp Q z x) → Q.cs.length u ≤ Q.cs.length u' := by
  classical
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : Q.G | ∀ x ∈ X, grp Q u x = grp Q z x} (fun u => Q.cs.length u) (Set.toFinite _) ⟨z, fun _ _ => rfl⟩
  refine ⟨u, hu, fun r hr hp => ?_, fun u' hu' => hmin u' hu'⟩
  by_contra hn
  have h := hmin (u * rootRefl Q.cs r) (fun x hx => by rw [grp_mul, refl_fix Q hp (hr.2 x hx)]; exact hu x hx)
  exact absurd (shorter Q u hp hn) (not_lt.2 h)

/-- **The dimension bound**: a face whose points lie in `E_L` has at most `n - |L|` labels. -/
theorem upper {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} (hW : WallSys Q G y) {L : Finset Q.B} {z : Q.G}
    {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : f ∈ G) (hfl : InFlat Q y L z f) : f.card + L.card ≤ Fintype.card Q.B := by
  classical
  let ρ : (Q.B →₀ ℝ) →ₗ[ℝ] (L → ℝ) := LinearMap.pi fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1)
  have hρ : Function.Surjective ρ := by
    intro t
    refine ⟨∑ j : L, t j • omegaV Q j.1, ?_⟩
    funext i
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1) (∑ j : L, t j • omegaV Q j.1) = t i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
      have h := U09b2Aux.omega_pair Q i.1 (simpleRoot i.1)
      change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1) (omegaV Q i.1) = _ at h
      rw [h]
      simp [simpleRoot]
    · intro j _ hji
      rw [map_smul, smul_eq_mul]
      have h := U09b2Aux.omega_pair Q j.1 (simpleRoot i.1)
      change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1) (omegaV Q j.1) = _ at h
      rw [h]
      have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [simpleRoot, this]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hker : Module.finrank ℝ (LinearMap.ker ρ) + L.card = Fintype.card Q.B := by
    have h := LinearMap.finrank_range_add_finrank_ker ρ
    rw [LinearMap.range_eq_top.2 hρ, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_finsupp_self] at h
    omega
  let w : f → LinearMap.ker ρ := fun a => ⟨grp Q z (y a.1), by
    rw [LinearMap.mem_ker]
    funext i
    exact hfl a.1 a.2 i.1 i.2⟩
  have hw : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp (LinearMap.ker ρ).subtype
    rw [linearIndependent_iff']
    intro s c hs a ha
    obtain ⟨g, _, h1, h2⟩ := hW f hf a.1 a.2
    have h := congrArg (fun v => bf Q v (grp Q z g)) hs
    simp only [Function.comp_apply, Submodule.subtype_apply] at h
    change bf Q (∑ b ∈ s, c b • grp Q z (y b.1)) (grp Q z g) = bf Q 0 (grp Q z g) at h
    rw [bf_sum, Finset.sum_eq_single a] at h
    · rw [smul_bf, bf_grp, bf_comm] at h
      have h0 : bf Q 0 (grp Q z g) = 0 := by unfold bf; simp
      rw [h0] at h
      exact (mul_eq_zero.1 h).resolve_right h2
    · intro b _ hba
      rw [smul_bf, bf_grp, bf_comm, h1 b.1 b.2 (fun h => hba (Subtype.ext h)), mul_zero]
    · exact fun h => (h ha).elim
  have := hw.fintype_card_le_finrank
  simp only [Fintype.card_coe] at this
  omega

end Flat

end HXFLAT

namespace HXFLAT

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 2. The simple flat normals are walls; completion of a face to a flat facet -/

section Complete

variable {Q : CoxFactor}

/-- A least facet over a face. -/
theorem least_ex {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} (ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ)
    (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : g ∈ G) :
    ∃ C ∈ G, C.card = Fintype.card Q.B ∧ g ⊆ C ∧ ∀ D ∈ G, D.card = Fintype.card Q.B → g ⊆ D → ky C ≤ ky D := by
  obtain ⟨C, hC, hc, hgC, he⟩ := kyL_mem (ky := ky) (hpure g hg)
  exact ⟨C, hC, hc, hgC, fun D hD hd hgD => he ▸ kyL_le hD hd hgD⟩

/-- **Simple flat normals are walls.** If `x0` keeps the positive roots orthogonal to `g` positive, `C` is a least facet over `g` and the points `x0 y_a`, `a ∈ g`,
lie in `E_L`, then for `i ∈ L` the root `x0⁻¹ α_i` is orthogonal to the vectors of `C` without one label outside `g`. -/
theorem hit {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} (hS : KeyP Q G y ky)
    {C g : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ G) (hc : C.card = Fintype.card Q.B) (hgC : g ⊆ C)
    (hmin : ∀ D ∈ G, D.card = Fintype.card Q.B → g ⊆ D → ky C ≤ ky D) {x0 : Q.G} (hk : Keeps Q y x0 g) {i : Q.B}
    (hgl : ∀ a ∈ g, bf Q (simpleRoot i) (grp Q x0 (y a)) = 0) :
    ∃ x ∈ C, x ∉ g ∧ ∀ a ∈ C, a ≠ x → bf Q (grp Q x0⁻¹ (simpleRoot i)) (y a) = 0 := by
  classical
  set r := grp Q x0⁻¹ (simpleRoot i) with hr
  have hx0r : grp Q x0 r = simpleRoot i := grp_inv_cancel x0 _
  have hperp : ∀ a ∈ g, bf Q r (y a) = 0 := by
    intro a ha
    rw [← bf_grp Q x0, hx0r]
    exact hgl a ha
  have hroot : r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs _ (simple_pos Q i).1
  have hpos : IsPosRoot Q r := by
    rcases sign_root Q hroot with h | h
    · exact h
    · exfalso
      have hm : -r ∈ RP Q (y '' (↑g : Set ((Q.B →₀ ℝ) × ℕ))) := ⟨h.1, by
        rintro _ ⟨a, ha, rfl⟩
        rw [neg_bf, hperp a ha, neg_zero]⟩
      have := hk _ hm h
      rw [map_neg, hx0r] at this
      exact neg_not_pos Q i this
  obtain ⟨_, hwall⟩ := hS C hC hc g hgC (fun x _ hxg C' hC' hc' hsub => hmin C' hC' hc' (fun a ha => hsub (Finset.mem_erase.2 ⟨fun h => hxg (h ▸ ha), hgC ha⟩)))
  obtain ⟨c, gg, hgg, he⟩ := hwall r hpos hperp
  have himg : simpleRoot i = ∑ x ∈ C.filter (fun x => x ∉ g), c x • grp Q x0 (gg x) := by
    rw [← hx0r, he, map_sum]
    exact Finset.sum_congr rfl fun x _ => map_smul _ _ _
  have hp (x) (hx : x ∈ C.filter (fun x => x ∉ g)) : IsPosRoot Q (grp Q x0 (gg x)) := by
    obtain ⟨hxC, hxg⟩ := Finset.mem_filter.1 hx
    obtain ⟨_, h2, h3⟩ := hgg x hxC hxg
    refine hk _ ⟨h2.1, ?_⟩ h2
    rintro _ ⟨a, ha, rfl⟩
    exact h3 a (hgC ha) (fun h => hxg (h ▸ ha))
  have hc0 (x) (hx : x ∈ C.filter (fun x => x ∉ g)) : 0 ≤ c x := (hgg x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2).1
  obtain ⟨x, hx, hcx⟩ : ∃ x ∈ C.filter (fun x => x ∉ g), c x ≠ 0 := by
    by_contra! h0
    apply root_ne_zero Q.cs (simple_pos Q i).1
    rw [himg]
    exact Finset.sum_eq_zero fun x hx => by rw [h0 x hx, zero_smul]
  have hcpos : 0 < c x := lt_of_le_of_ne (hc0 x hx) (Ne.symm hcx)
  have hsupp (j : Q.B) (hj : j ≠ i) : grp Q x0 (gg x) j = 0 := by
    have h1 : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, Ne.symm hj]
    rw [himg, Finsupp.finsetSum_apply] at h1
    have hle : c x * grp Q x0 (gg x) j ≤ ∑ y ∈ C.filter (fun x => x ∉ g), (c y • grp Q x0 (gg y)) j := by
      rw [← smul_eq_mul, ← Finsupp.smul_apply]
      exact Finset.single_le_sum (f := fun y => (c y • grp Q x0 (gg y)) j) (fun y hy => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact mul_nonneg (hc0 y hy) ((hp y hy).2 j)) hx
    rw [h1] at hle
    have := (hp x hx).2 j
    nlinarith
  have hmul : grp Q x0 (gg x) = (grp Q x0 (gg x) i) • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [simpleRoot]
    · rw [hsupp j hj, Finsupp.smul_apply, smul_eq_mul]
      simp [simpleRoot, Ne.symm hj]
  have hgx : gg x = r := by
    have h := HXWALAux.pos_eq_of_multiple Q (hp x hx) (simple_pos Q i) _ hmul
    rw [hr, ← h, grp_cancel_inv]
  obtain ⟨hxC, hxg⟩ := Finset.mem_filter.1 hx
  refine ⟨x, hxC, hxg, fun a ha hax => ?_⟩
  rw [← hgx]
  exact (hgg x hxC hxg).2.2 a ha hax

/-- **Completion.** Every face `[g, z]` of `K_L` lies in a face `[f0, x0]` of `K_L` with `n - |L|` labels, `x0` the shortest element of `z W_g`, `f0` inside a least facet
over `g`. -/
theorem complete {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} (hS : KeyP Q G y ky)
    (hG : ∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) (hW : WallSys Q G y)
    {L : Finset Q.B} {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : g ∈ G) {z : Q.G} (hgl : InFlat Q y L z g) :
    ∃ (f0 : Finset ((Q.B →₀ ℝ) × ℕ)) (x0 : Q.G) (C : Finset ((Q.B →₀ ℝ) × ℕ)), f0 ∈ G ∧ g ⊆ f0 ∧ f0 ⊆ C ∧ C ∈ G ∧ C.card = Fintype.card Q.B ∧
      (∀ D ∈ G, D.card = Fintype.card Q.B → g ⊆ D → ky C ≤ ky D) ∧ f0.card + L.card = Fintype.card Q.B ∧ InFlat Q y L x0 f0 ∧
      (∀ a ∈ g, grp Q x0 (y a) = grp Q z (y a)) ∧ Keeps Q y x0 g ∧
      ∀ u : Q.G, (∀ a ∈ g, grp Q u (y a) = grp Q z (y a)) → Q.cs.length x0 ≤ Q.cs.length u := by
  classical
  obtain ⟨C, hC, hc, hgC, hmin⟩ := least_ex ky hpure hg
  obtain ⟨x0, hx0, hk, hlen⟩ := shortest (Q := Q) (y '' (↑g : Set ((Q.B →₀ ℝ) × ℕ))) z
  have hagree : ∀ a ∈ g, grp Q x0 (y a) = grp Q z (y a) := fun a ha => hx0 _ ⟨a, ha, rfl⟩
  have hgl0 : InFlat Q y L x0 g := fun a ha i hi => by rw [hagree a ha]; exact hgl a ha i hi
  have hx : ∀ i ∈ L, ∃ x ∈ C, x ∉ g ∧ ∀ a ∈ C, a ≠ x → bf Q (grp Q x0⁻¹ (simpleRoot i)) (y a) = 0 :=
    fun i hi => hit hS hC hc hgC hmin hk (fun a ha => hgl0 a ha i hi)
  choose xf hxf using hx
  let f0 := C.filter fun a => ∀ i ∈ L, bf Q (simpleRoot i) (grp Q x0 (y a)) = 0
  have hf0G : f0 ∈ G := hG C hC f0 (Finset.filter_subset _ _)
  have hgf0 : g ⊆ f0 := fun a ha => Finset.mem_filter.2 ⟨hgC ha, hgl0 a ha⟩
  have hfl : InFlat Q y L x0 f0 := fun a ha => (Finset.mem_filter.1 ha).2
  have hup := upper hW hf0G hfl
  have hsd : C \ f0 ⊆ L.attach.image fun i => xf i.1 i.2 := by
    intro a ha
    obtain ⟨haC, haf⟩ := Finset.mem_sdiff.1 ha
    have : ¬ ∀ i ∈ L, bf Q (simpleRoot i) (grp Q x0 (y a)) = 0 := fun h => haf (Finset.mem_filter.2 ⟨haC, h⟩)
    obtain ⟨i, hi, hne⟩ := not_forall₂.1 this
    refine Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
    by_contra hax
    apply hne
    have h := (hxf i hi).2.2 a haC (Ne.symm hax)
    rw [← bf_grp Q x0, grp_inv_cancel] at h
    exact h
  have hcard : (C \ f0).card ≤ L.card := (Finset.card_le_card hsd).trans (Finset.card_image_le.trans (by simp))
  have hsplit : (C \ f0).card + f0.card = C.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  refine ⟨f0, x0, C, hf0G, hgf0, Finset.filter_subset _ _, hC, hc, hmin, by omega, hfl, hagree, hk, fun u hu => hlen u ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hu a ha

end Complete

end HXFLAT

namespace HXFLAT

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 3. The flat sheets: by the length of `z`, then by the least key of a facet over the labels -/

section Shell

variable {Q : CoxFactor}

theorem erase_sub {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {z : Q.G} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ f) :
    (sheetFace Q y z f).erase ⟨x.1, x.2, grp Q z (y x)⟩ ⊆ sheetFace Q y z (f.erase x) := by
  intro u hu
  obtain ⟨hne, hu'⟩ := Finset.mem_erase.1 hu
  rw [mem_sheet] at hu' ⊢
  refine ⟨Finset.mem_erase.2 ⟨fun h => hne ?_, hu'.1⟩, hu'.2⟩
  rcases u with ⟨r, c, p⟩
  dsimp only at h hu'
  subst h
  rw [hu'.2]

/-- **The ridge.** If no flat facet with a smaller key than `[f, z]` contains the face `[h, z]`, `h ⊆ f`, then `z` is the shortest element of `z W_h` and the least key over
`h` is the least key over `f`. -/
theorem ridge_least {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} (hS : KeyP Q G y ky)
    (hG : ∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) (hW : WallSys Q G y)
    {L : Finset Q.B} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hfG : f ∈ G) (hfl : InFlat Q y L z f) {h : Finset ((Q.B →₀ ℝ) × ℕ)} (hh : h ⊆ f)
    (hno : ∀ (f' : Finset ((Q.B →₀ ℝ) × ℕ)) (z' : Q.G), f' ∈ G → f'.card + L.card = Fintype.card Q.B → InFlat Q y L z' f' → Keeps Q y z' f' → h ⊆ f' →
      (∀ a ∈ h, grp Q z' (y a) = grp Q z (y a)) → ¬ toLex (Q.cs.length z', kyL Q G ky f') < toLex (Q.cs.length z, kyL Q G ky f)) :
    Keeps Q y z h ∧ kyL Q G ky h = kyL Q G ky f := by
  have hhG : h ∈ G := hG f hfG h hh
  obtain ⟨f0, x0, C, hf0G, hhf0, hf0C, hC, hc, hmin, hc0, hfl0, hag, hk0, hlen⟩ := complete hS hG hpure hW hhG (fun a ha => hfl a (hh ha))
  have hn := hno f0 x0 hf0G hc0 hfl0 (keeps_mono hhf0 hk0) hhf0 hag
  have hle : Q.cs.length x0 ≤ Q.cs.length z := hlen z fun _ _ => rfl
  have heq : Q.cs.length x0 = Q.cs.length z := by
    by_contra hne
    exact hn (Prod.Lex.toLex_lt_toLex.2 (Or.inl (lt_of_le_of_ne hle hne)))
  have hzx : z = x0 := by
    rcases coset_min Q _ x0 hk0 z (by rintro _ ⟨a, ha, rfl⟩; exact (hag a ha).symm) with h | h
    · exact h
    · omega
  subst hzx
  refine ⟨hk0, le_antisymm (kyL_mono hpure hfG hh) ?_⟩
  have h1 : kyL Q G ky f0 ≤ kyL Q G ky h := by
    obtain ⟨D, hD, hd, hhD, he⟩ := kyL_mem (ky := ky) (hpure h hhG)
    rw [← he]
    exact (kyL_le hC hc hf0C).trans (hmin D hD hd hhD)
  have h2 : ¬ kyL Q G ky f0 < kyL Q G ky f := fun hlt => hn (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩))
  omega

/-- **The first facet over a face.** Let `C` be a facet of least key over `f`. If `z` is the shortest element of `z W_f` and of every `z W_(f - x)`, `x ∈ f \ g`,
and these ridges have the least key of `f`, then `z` is the shortest element of `z W_g` and `C` is the only facet of least key over `g`. -/
theorem first {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} (hS : KeyP Q G y ky)
    {f C : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hC : C ∈ G) (hc : C.card = Fintype.card Q.B) (hfC : f ⊆ C) (hCk : ky C = kyL Q G ky f)
    {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hgf : g ⊆ f) (hk : Keeps Q y z f)
    (hr : ∀ x ∈ f, x ∉ g → Keeps Q y z (f.erase x) ∧ kyL Q G ky (f.erase x) = kyL Q G ky f) :
    Keeps Q y z g ∧ ∀ D ∈ G, D.card = Fintype.card Q.B → g ⊆ D → D ≠ C → ky C < ky D := by
  classical
  obtain ⟨hstrict, hwall⟩ := hS C hC hc g (hgf.trans hfC) (fun x hxC hxg C' hC' hc' hsub => by
    by_cases hxf : x ∈ f
    · rw [hCk, ← (hr x hxf hxg).2]
      exact kyL_le hC' hc' fun a ha => hsub (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 ha).1, hfC (Finset.mem_of_mem_erase ha)⟩)
    · rw [hCk]
      exact kyL_le hC' hc' fun a ha => hsub (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ ha), hfC ha⟩))
  refine ⟨fun r hr' hp => ⟨geometricRepresentation_mem_roots Q.cs z hp.1, ?_⟩, hstrict⟩
  obtain ⟨c, gg, hgg, he⟩ := hwall r hp fun a ha => hr'.2 _ ⟨a, ha, rfl⟩
  intro i
  rw [he, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun x hx => ?_
  obtain ⟨hxC, hxg⟩ := Finset.mem_filter.1 hx
  obtain ⟨hc0, hgp, hgo⟩ := hgg x hxC hxg
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg hc0 ?_
  by_cases hxf : x ∈ f
  · refine ((hr x hxf hxg).1 (gg x) ⟨hgp.1, ?_⟩ hgp).2 i
    rintro _ ⟨a, ha, rfl⟩
    exact hgo a (hfC (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.1 ha).1
  · refine (hk (gg x) ⟨hgp.1, ?_⟩ hgp).2 i
    rintro _ ⟨a, ha, rfl⟩
    exact hgo a (hfC ha) fun h => hxf (h ▸ ha)

/-- **Later.** If `z` is the shortest element of `z W_g` and `C`, a facet of least key over `f`, is the only facet of least key over `g`, then every other flat facet
`[f', z']` over `[g, z]` has a larger key than `[f, z]`. -/
theorem later {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ} (hW : WallSys Q G y)
    (hG : ∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) {L : Finset Q.B}
    {f C : Finset ((Q.B →₀ ℝ) × ℕ)} {z : Q.G} (hfc : f.card + L.card = Fintype.card Q.B) (hfl : InFlat Q y L z f)
    (hC : C ∈ G) (hfC : f ⊆ C) (hCk : ky C = kyL Q G ky f) {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hgf : g ⊆ f) (hkg : Keeps Q y z g)
    (hstrict : ∀ D ∈ G, D.card = Fintype.card Q.B → g ⊆ D → D ≠ C → ky C < ky D)
    {f' : Finset ((Q.B →₀ ℝ) × ℕ)} {z' : Q.G} (hf' : f' ∈ G) (hf'c : f'.card + L.card = Fintype.card Q.B) (hf'l : InFlat Q y L z' f')
    (hgf' : g ⊆ f') (hag : ∀ a ∈ g, grp Q z (y a) = grp Q z' (y a)) :
    (f' = f ∧ z' = z) ∨ toLex (Q.cs.length z, kyL Q G ky f) < toLex (Q.cs.length z', kyL Q G ky f') := by
  classical
  rcases coset_min Q _ z hkg z' (by rintro _ ⟨a, ha, rfl⟩; exact (hag a ha).symm) with hzz | hlt
  · subst z'
    have hgk : ky C ≤ kyL Q G ky f' := by
      obtain ⟨D, hD, hd, hf'D, he⟩ := kyL_mem (ky := ky) (hpure f' hf')
      rw [← he]
      by_cases hDC : D = C
      · rw [hDC]
      · exact (hstrict D hD hd (hgf'.trans hf'D) hDC).le
    rw [hCk] at hgk
    rcases lt_or_eq_of_le hgk with hlt | heq
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩))
    · left
      refine ⟨?_, rfl⟩
      obtain ⟨D, hD, hd, hf'D, he⟩ := kyL_mem (ky := ky) (hpure f' hf')
      have hDC : D = C := by
        by_contra hne
        have := hstrict D hD hd (hgf'.trans hf'D) hne
        omega
      subst hDC
      let S := D.filter fun a => ∀ i ∈ L, bf Q (simpleRoot i) (grp Q z (y a)) = 0
      have hS : S.card + L.card ≤ Fintype.card Q.B := upper hW (hG D hC S (Finset.filter_subset _ _)) fun a ha => (Finset.mem_filter.1 ha).2
      have h1 : f ⊆ S := fun a ha => Finset.mem_filter.2 ⟨hfC ha, hfl a ha⟩
      have h2 : f' ⊆ S := fun a ha => Finset.mem_filter.2 ⟨hf'D ha, hf'l a ha⟩
      rw [Finset.eq_of_subset_of_card_le h2 (by omega), Finset.eq_of_subset_of_card_le h1 (by omega)]
  · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt))

/-- the faces `[f, z]`, `f ∈ G`, whose points lie in `E_L` have an interval shelling by facets with `n - |L|` vertices: by the length of `z`, then by
the least key of a facet over `f`. -/
theorem flat_sheets (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (hS : KeySys Q G y) (hW : WallSys Q G y) (L : Finset Q.B)
    (K : Finset (Finset (FussVtx Q.B))) (hK : ∀ s, s ∈ K ↔ ∃ f ∈ G, ∃ z, s = sheetFace Q y z f ∧ InFlat Q y L z f) :
    IsComplex K ∧ IvShell K (Fintype.card Q.B - L.card) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨hG0, hG, hpure, ky, hkey⟩ := hS
  have hS' : KeyP Q G y ky := hkey
  have hcx : IsComplex K := by
    refine ⟨(hK _).2 ⟨∅, hG0, 1, by simp [sheetFace], fun a ha => by simp at ha⟩, fun s hs t hts => ?_⟩
    obtain ⟨f, hf, z, rfl, hfl⟩ := (hK s).1 hs
    obtain ⟨g, hg, rfl⟩ := sheet_of_sub Q hts
    exact (hK _).2 ⟨g, hG f hf g hg, z, rfl, fun a ha => hfl a (hg ha)⟩
  refine ⟨hcx, ?_⟩
  let ι := {p : Finset ((Q.B →₀ ℝ) × ℕ) × Q.G // p.1 ∈ G ∧ p.1.card + L.card = Fintype.card Q.B ∧ InFlat Q y L p.2 p.1 ∧ Keeps Q y p.2 p.1}
  have : Finite ι := by
    have : Finite {C : Finset ((Q.B →₀ ℝ) × ℕ) // C ∈ G} := inferInstance
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, i.2.1⟩, i.1.2) : {C : Finset ((Q.B →₀ ℝ) × ℕ) // C ∈ G} × Q.G)) ?_
    rintro ⟨⟨C, z⟩, h⟩ ⟨⟨C', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let : Fintype ι := Fintype.ofFinite ι
  let F (i : ι) := sheetFace Q y i.1.2 i.1.1
  let kk (i : ι) : ℕ ×ₗ ℕ := toLex (Q.cs.length i.1.2, kyL Q G ky i.1.1)
  let R (i : ι) : Finset (FussVtx Q.B) := (F i).filter fun x => ∃ j, kk j < kk i ∧ (F i).erase x ⊆ F j
  refine shell_of_key K hcx _ F R kk (fun i => (sheet_card Q _ _ _).trans (by have := i.2.2.1; omega)) (fun i => (hK _).2 ⟨_, i.2.1, _, rfl, i.2.2.2.1⟩)
    (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · intro s hs
    obtain ⟨g, hg, z, rfl, hgl⟩ := (hK s).1 hs
    obtain ⟨f0, x0, C, hf0, hgf0, -, -, -, -, hc0, hfl0, hag, hk0, -⟩ := complete hS' hG hpure hW hg hgl
    exact ⟨⟨(f0, x0), hf0, hc0, hfl0, keeps_mono hgf0 hk0⟩, (sheet_sub Q).2 ⟨hgf0, fun a ha => (hag a ha).symm⟩⟩
  · intro i s hs hr
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 hx
    exact ⟨j, hj, fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hxs (h ▸ hu), hs hu⟩)⟩
  · rintro ⟨⟨f, z⟩, hfG, hfc, hfl, hk⟩ s hs hr
    obtain ⟨g, hgf, rfl⟩ := sheet_of_sub Q hs
    obtain ⟨C, hC, hc, hfC, hCk⟩ := kyL_mem (ky := ky) (hpure f hfG)
    have hrid : ∀ x ∈ f, x ∉ g → Keeps Q y z (f.erase x) ∧ kyL Q G ky (f.erase x) = kyL Q G ky f := by
      intro x hx hxg
      refine ridge_least hS' hG hpure hW hfG hfl (Finset.erase_subset x f) ?_
      intro f' z' hf' hf'c hf'l hk' hsub hag hlt
      have hv : (⟨x.1, x.2, grp Q z (y x)⟩ : FussVtx Q.B) ∈ R ⟨(f, z), hfG, hfc, hfl, hk⟩ := by
        refine Finset.mem_filter.2 ⟨(mem_sheet Q).2 ⟨hx, rfl⟩, ⟨(f', z'), hf', hf'c, hf'l, hk'⟩, hlt, ?_⟩
        exact (erase_sub hx).trans ((sheet_sub Q).2 ⟨hsub, fun a ha => (hag a ha).symm⟩)
      exact hxg ((mem_sheet Q).1 (hr hv)).1
    obtain ⟨hkg, hstrict⟩ := first hS' hC hc hfC hCk hgf hk hrid
    rintro ⟨⟨f', z'⟩, hf', hf'c, hf'l, hk'⟩ hs'
    obtain ⟨hgf', hag⟩ := (sheet_sub Q).1 hs'
    rcases later hW hG hpure hfc hfl hC hfC hCk hgf hkg hstrict hf' hf'c hf'l hgf' hag with ⟨rfl, rfl⟩ | hlt
    · exact Or.inl rfl
    · exact Or.inr hlt

end Shell

end HXFLAT

namespace HXFLAT

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 4. The end: walls of the faces of the `m`-cluster complex, the flat part of `CPF^(m)(W)` -/

section End

variable (Q : CoxFactor) (m : ℕ)

theorem perp_code (hm : 1 ≤ m) {a : (Q.B →₀ ℝ) × ℕ} (ha : a ∈ labelsM Q.cs m) (r : Q.B →₀ ℝ) :
    bf Q r (lam Q a.1) = 0 ↔ bf Q r (vec Q m true (code Q m a)) = 0 := by
  rw [vec_perp, perp_L]
  have h := (mem_labels Q m hm).1 ha
  generalize code Q m a = x at h
  have hn (i : Q.B) : lam Q (-simpleRoot i) = -lam Q (simpleRoot i) := (HXU06.U06dAux.lamE Q).map_neg (simpleRoot i)
  rcases h with ⟨_, _, _, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩
  · exact Iff.rfl
  · dsimp only
    rw [hn, bf_neg, neg_eq_zero]
  · dsimp only
    rw [hn, bf_neg, neg_eq_zero]

/-- Every face of the `m`-cluster complex has a wall root at each of its labels (from the coded faces). -/
theorem whole_wall (hm : 1 ≤ m) : WallSys Q (gammaM Q.chi m) fun a => lam Q a.1 := by
  intro f hf x hx
  obtain ⟨hl, hF⟩ := (mem_gamma Q m hm).1 hf
  obtain ⟨g, hg, h1, h2⟩ := wall Q m hF (Finset.mem_image_of_mem (code Q m) hx)
  have inj : ∀ a ∈ f, ∀ b ∈ f, code Q m a = code Q m b → a = b := fun a ha b hb h => by
    rw [← cod_icode Q m ((mem_labels Q m hm).1 (hl a ha)), h, cod_icode Q m ((mem_labels Q m hm).1 (hl b hb))]
  exact ⟨g, hg, fun a ha hax => (perp_code Q m hm (hl a ha) g).2 (h1 _ (Finset.mem_image_of_mem _ ha) fun h => hax (inj a ha x hx h)),
    fun h => h2 ((perp_code Q m hm (hl x hx) g).1 h)⟩

theorem mem_cpf_sheet (s : Finset (FussVtx Q.B)) :
    s ∈ cpfM Q.cs Q.chi m ↔ ∃ f ∈ gammaM Q.chi m, ∃ z, s = sheetFace Q (fun a => lam Q a.1) z f := by
  rw [mem_cpfM]
  constructor
  · rintro ⟨f, hf, u, h⟩
    refine ⟨f, hf, u * (cw Q)⁻¹, ?_⟩
    rw [← Finset.coe_inj, ← h, sheet_coe]
    refine Set.image_congr fun a _ => congrArg (FussVtx.mk a.1 a.2) ?_
    rw [grp_mul]
    exact congrArg (grp Q u) (geometricRepresentation_inv_apply_apply Q.cs (cw Q) _).symm
  · rintro ⟨f, hf, z, rfl⟩
    refine ⟨f, hf, z * cw Q, ?_⟩
    rw [sheet_coe]
    refine Set.image_congr fun a _ => congrArg (FussVtx.mk a.1 a.2) ?_
    exact grp_mul Q z (cw Q) _

/-- `K_L` is pure and shellable, with facets of `n - |L|` vertices. -/
theorem flat (hm : 1 ≤ m) (L : Finset Q.B) :
    Shellable (FLAT.flatPart Q.cs Q.chi m L) ∧ ((Fintype.card Q.B - L.card : ℕ) : ℤ) = dim (FLAT.flatPart Q.cs Q.chi m L) + 1 := by
  classical
  obtain ⟨h1, h2⟩ := flat_sheets (Q := Q) (gammaM Q.chi m) (fun a => lam Q a.1) (whole_key Q m hm) (whole_wall Q m hm) L
    (FLAT.flatPart Q.cs Q.chi m L) (fun s => by
      unfold FLAT.flatPart
      rw [Finset.mem_filter, mem_cpf_sheet]
      constructor
      · rintro ⟨⟨f, hf, z, rfl⟩, hfl⟩
        refine ⟨f, hf, z, rfl, fun a ha i hi => ?_⟩
        exact hfl ⟨a.1, a.2, grp Q z (lam Q a.1)⟩ ((mem_sheet Q).2 ⟨ha, rfl⟩) i hi
      · rintro ⟨f, hf, z, rfl, hfl⟩
        refine ⟨⟨f, hf, z, rfl⟩, fun v hv i hi => ?_⟩
        obtain ⟨hv1, hv2⟩ := (mem_sheet Q).1 hv
        rw [hv2]
        exact hfl _ hv1 i hi)
  exact HXSHCMAux.interval_shellable _ _ _ h1 h2

end End

end HXFLAT
namespace HXFLAT

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 5. The identity rows: `Fix(w) = v E_P`, and `K(1, w)` is `K_P` moved by `v` -/

section Rows

/-- An interval shelling and a complex are carried along an injective map of the vertices. -/
theorem ivshell_map {V V' : Type} [LinearOrder V] [LinearOrder V'] (φ : V → V') (hφ : Function.Injective φ) {K : Finset (Finset V)} {m : ℕ}
    (hK : IsComplex K) (h : IvShell K m) : IsComplex (K.image (Finset.image φ)) ∧ IvShell (K.image (Finset.image φ)) m := by
  classical
  have himg : ∀ {S T : Finset V}, S.image φ ⊆ T.image φ ↔ S ⊆ T := fun {S T} => Finset.image_subset_image_iff hφ
  have hinj : Function.Injective (Finset.image φ : Finset V → Finset V') := Finset.image_injective hφ
  have hmem : ∀ {S : Finset V}, S.image φ ∈ K.image (Finset.image φ) ↔ S ∈ K := fun {S} => by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨T, hT, he⟩
      rwa [← hinj he]
    · exact fun hS => ⟨S, hS, rfl⟩
  have hsub : ∀ {S : Finset V'} {T : Finset V}, S ⊆ T.image φ → ∃ S0 ⊆ T, S = S0.image φ := by
    intro S T h
    refine ⟨T.filter fun x => φ x ∈ S, Finset.filter_subset _ _, ?_⟩
    ext b
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (h hb)
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨_, hb⟩, rfl⟩
      exact hb
  obtain ⟨N, Fc, τ, h1, h2⟩ := h
  refine ⟨⟨Finset.mem_image.2 ⟨∅, hK.1, by simp⟩, fun s hs t hts => ?_⟩, N, fun i => (Fc i).image φ, fun i => (τ i).image φ,
    fun i hi => ⟨?_, Finset.image_subset_image (h1 i hi).2.1, fun S hS => ?_⟩, fun S hS => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨S0, hS0, rfl⟩ := hsub hts
    exact hmem.2 (hK.2 T hT S0 hS0)
  · rw [Finset.card_image_of_injective _ hφ]
    exact (h1 i hi).1
  · obtain ⟨S0, hS0, rfl⟩ := hsub hS
    simp only [hmem, himg]
    exact (h1 i hi).2.2 S0 hS0
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨i, hi, hTi⟩ := h2 T hT
    exact ⟨i, hi, Finset.image_subset_image hTi⟩

variable (Q : CoxFactor) (m : ℕ)

/-- **`Fix(w)` is a moved standard flat**: there are `v ∈ W` and a set `P` of nodes with `Fix(w) = v E_P`. -/
theorem fix_flat (w : Q.G) : ∃ (v : Q.G) (P : Finset Q.B), ∀ z : Q.B →₀ ℝ, grp Q w z = z ↔ ∀ i ∈ P, bf Q (simpleRoot i) (grp Q v⁻¹ z) = 0 := by
  classical
  obtain ⟨y, hy⟩ := HXU06.U06oAux.joint_fixer Q {x | grp Q w x = x}
  obtain ⟨v, x, P, hvx, hfix, -⟩ := HXU06.U06oAux.dominant_fixer Q y
  have hsi (i : Q.B) (u : Q.B →₀ ℝ) : grp Q (Q.cs.simple i) u = u ↔ bf Q (simpleRoot i) u = 0 := by
    have h := F16.Glue.geometricRepresentation_simple_apply Q.cs i u
    change grp Q (Q.cs.simple i) u = u - (2 * bf Q (simpleRoot i) u) • simpleRoot i at h
    rw [h]
    constructor
    · intro he
      have h0 : (2 * bf Q (simpleRoot i) u) • (simpleRoot i : Q.B →₀ ℝ) = 0 := by
        have := congrArg (fun t => u - t) he
        simpa using this
      rcases smul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact absurd h0 (root_ne_zero Q.cs (simple_pos Q i).1)
    · intro h0
      rw [h0]
      simp
  have hone (u : Q.B →₀ ℝ) : grp Q 1 u = u := geometricRepresentation_one_apply Q.cs u
  refine ⟨v, P, fun z => ⟨fun hz i hi => ?_, fun hz => ?_⟩⟩
  · have hs : grp Q (Q.cs.simple i) x = x := (hfix _).2 (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    have hy' : grp Q (v * Q.cs.simple i * v⁻¹) y = y := by
      rw [← hvx, grp_mul, grp_mul, grp_cancel_inv, hs]
    have h1 := (hy _).1 hy' z hz
    have h2 : grp Q (Q.cs.simple i) (grp Q v⁻¹ z) = grp Q v⁻¹ z := by
      have := congrArg (grp Q v⁻¹) h1
      rwa [grp_mul, grp_mul, grp_cancel_inv] at this
    exact (hsi i _).1 h2
  · have hwy : grp Q w y = y := (hy w).2 fun x hx => hx
    have hc : grp Q (v⁻¹ * w * v) x = x := by
      rw [grp_mul, grp_mul, hvx, hwy, ← hvx, grp_cancel_inv]
    have hmem := (hfix _).1 hc
    have hpar : ∀ t ∈ F16.parabolic Q.cs ↑P, grp Q t (grp Q v⁻¹ z) = grp Q v⁻¹ z := by
      intro t ht
      induction ht using Subgroup.closure_induction with
      | mem t ht =>
        obtain ⟨i, hi, rfl⟩ := ht
        exact (hsi i _).2 (hz i hi)
      | one => exact hone _
      | mul a b _ _ ha hb => rw [grp_mul, hb, ha]
      | inv a _ ha =>
        conv_lhs => rw [← ha]
        exact grp_cancel_inv a _
    have h3 := hpar _ hmem
    rw [grp_mul, grp_mul, grp_inv_cancel] at h3
    have := congrArg (grp Q v) h3
    rwa [grp_inv_cancel, grp_inv_cancel] at this

/-- The dimension of the standard flat `E_L` is `n - |L|`. -/
theorem rank_flat (L : Finset Q.B) :
    Module.finrank ℝ (LinearMap.ker (LinearMap.pi fun i : L => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))) + L.card = Fintype.card Q.B := by
  classical
  let ρ : (Q.B →₀ ℝ) →ₗ[ℝ] (L → ℝ) := LinearMap.pi fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1)
  have hρ : Function.Surjective ρ := by
    intro t
    refine ⟨∑ j : L, t j • omegaV Q j.1, ?_⟩
    funext i
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1) (∑ j : L, t j • omegaV Q j.1) = t i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
      have h := U09b2Aux.omega_pair Q i.1 (simpleRoot i.1)
      change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1) (omegaV Q i.1) = _ at h
      rw [h]
      simp [simpleRoot]
    · intro j _ hji
      rw [map_smul, smul_eq_mul]
      have h := U09b2Aux.omega_pair Q j.1 (simpleRoot i.1)
      change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1) (omegaV Q j.1) = _ at h
      rw [h]
      have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [simpleRoot, this]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h := LinearMap.finrank_range_add_finrank_ker ρ
  rw [LinearMap.range_eq_top.2 hρ, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_finsupp_self] at h
  change Module.finrank ℝ (LinearMap.ker ρ) + L.card = _
  omega

/-- `dim Fix(w) = n - |P|`. -/
theorem fix_rank (w v : Q.G) (P : Finset Q.B) (hvP : ∀ z : Q.B →₀ ℝ, grp Q w z = z ↔ ∀ i ∈ P, bf Q (simpleRoot i) (grp Q v⁻¹ z) = 0) :
    (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id)) : ℤ) = Fintype.card Q.B - P.card := by
  classical
  let ρ : (Q.B →₀ ℝ) →ₗ[ℝ] (P → ℝ) := LinearMap.pi fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1)
  let e : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ) := LinearEquiv.ofLinear (grp Q v) (grp Q v⁻¹) (LinearMap.ext fun x => grp_inv_cancel v x)
    (LinearMap.ext fun x => grp_cancel_inv v x)
  have hk : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id) = (LinearMap.ker ρ).map (e : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_map]
    change grp Q w z - z = 0 ↔ _
    rw [sub_eq_zero, hvP]
    constructor
    · intro h
      refine ⟨grp Q v⁻¹ z, ?_, grp_inv_cancel v z⟩
      rw [LinearMap.mem_ker]
      funext i
      exact h i.1 i.2
    · rintro ⟨u, hu, rfl⟩ i hi
      have := congrFun ((LinearMap.mem_ker).1 hu) ⟨i, hi⟩
      change bf Q (simpleRoot i) (grp Q v⁻¹ (grp Q v u)) = 0
      rw [grp_cancel_inv]
      exact this
  rw [hk, LinearEquiv.finrank_map_eq]
  have := rank_flat Q P
  have hle : P.card ≤ Fintype.card Q.B := Finset.card_le_univ P
  change Module.finrank ℝ (LinearMap.ker ρ) + P.card = _ at this
  omega

/-- The vertex map `(β, k, p) ↦ (β, k, v p)`. -/
noncomputable def vmap (v : Q.G) (p : FussVtx Q.B) : FussVtx Q.B := ⟨p.root, p.colour, grp Q v p.pt⟩

theorem vmap_inj (v : Q.G) : Function.Injective (vmap Q v) := by
  rintro ⟨r, c, p⟩ ⟨r', c', p'⟩ h
  simp only [vmap, FussVtx.mk.injEq] at h
  obtain ⟨rfl, rfl, h3⟩ := h
  have := congrArg (grp Q v⁻¹) h3
  rw [grp_cancel_inv, grp_cancel_inv] at this
  rw [this]

theorem image_sheet (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (v z : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) :
    (sheetFace Q y z f).image (vmap Q v) = sheetFace Q y (v * z) f := by
  classical
  unfold sheetFace
  rw [Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  simp only [Function.comp_apply, vmap, grp_mul]

theorem flat_iv (hm : 1 ≤ m) (L : Finset Q.B) :
    IsComplex (FLAT.flatPart Q.cs Q.chi m L) ∧ IvShell (FLAT.flatPart Q.cs Q.chi m L) (Fintype.card Q.B - L.card) := by
  classical
  exact flat_sheets (Q := Q) (gammaM Q.chi m) (fun a => lam Q a.1) (whole_key Q m hm) (whole_wall Q m hm) L
    (FLAT.flatPart Q.cs Q.chi m L) (fun s => by
      unfold FLAT.flatPart
      rw [Finset.mem_filter, mem_cpf_sheet]
      constructor
      · rintro ⟨⟨f, hf, z, rfl⟩, hfl⟩
        refine ⟨f, hf, z, rfl, fun a ha i hi => ?_⟩
        exact hfl ⟨a.1, a.2, grp Q z (lam Q a.1)⟩ ((mem_sheet Q).2 ⟨ha, rfl⟩) i hi
      · rintro ⟨f, hf, z, rfl, hfl⟩
        refine ⟨⟨f, hf, z, rfl⟩, fun v hv i hi => ?_⟩
        obtain ⟨hv1, hv2⟩ := (mem_sheet Q).1 hv
        rw [hv2]
        exact hfl _ hv1 i hi)

/-- `K(1, w)` is `K_P` moved by `v`. -/
theorem row_eq (w v : Q.G) (P : Finset Q.B) (hvP : ∀ z : Q.B →₀ ℝ, grp Q w z = z ↔ ∀ i ∈ P, bf Q (simpleRoot i) (grp Q v⁻¹ z) = 0) :
    FLAT.rowPart Q.cs Q.chi m w = (FLAT.flatPart Q.cs Q.chi m P).image (Finset.image (vmap Q v)) := by
  classical
  ext s
  simp only [FLAT.rowPart, Finset.mem_filter]
  rw [mem_cpf_sheet, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, z, rfl⟩, hfix⟩
    refine ⟨sheetFace Q (fun a => lam Q a.1) (v⁻¹ * z) f, ?_, by rw [image_sheet, mul_inv_cancel_left]⟩
    unfold FLAT.flatPart
    refine Finset.mem_filter.2 ⟨(mem_cpf_sheet Q m _).2 ⟨f, hf, _, rfl⟩, fun p hp i hi => ?_⟩
    obtain ⟨hp1, hp2⟩ := (mem_sheet Q).1 hp
    rw [hp2]
    have h := hfix ⟨p.root, p.colour, grp Q z (lam Q p.root)⟩ ((mem_sheet Q).2 ⟨hp1, rfl⟩)
    have := (hvP _).1 h i hi
    change bf Q (simpleRoot i) (grp Q (v⁻¹ * z) (lam Q p.root)) = 0
    rw [grp_mul]
    exact this
  · rintro ⟨t, ht, rfl⟩
    unfold FLAT.flatPart at ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    obtain ⟨f, hf, z, rfl⟩ := (mem_cpf_sheet Q m _).1 ht1
    rw [image_sheet]
    refine ⟨⟨f, hf, v * z, rfl⟩, fun p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ := (mem_sheet Q).1 hp
    rw [hp2]
    refine (hvP _).2 fun i hi => ?_
    have h := ht2 ⟨p.root, p.colour, grp Q z (lam Q p.root)⟩ ((mem_sheet Q).2 ⟨hp1, rfl⟩) i hi
    change bf Q (simpleRoot i) (grp Q v⁻¹ (grp Q (v * z) (lam Q p.root))) = 0
    rw [grp_mul, grp_cancel_inv]
    exact h

/-- `K(1, w)` is pure and shellable, with facets of `dim Fix(w)` vertices. -/
theorem rows (hm : 1 ≤ m) (w : Q.G) :
    Shellable (FLAT.rowPart Q.cs Q.chi m w) ∧
      dim (FLAT.rowPart Q.cs Q.chi m w) + 1 = (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id)) : ℤ) := by
  obtain ⟨v, P, hvP⟩ := fix_flat Q w
  obtain ⟨hc, hiv⟩ := flat_iv Q m hm P
  obtain ⟨hc', hiv'⟩ := ivshell_map (vmap Q v) (vmap_inj Q v) hc hiv
  obtain ⟨h1, h2⟩ := HXSHCMAux.interval_shellable _ _ _ hc' hiv'
  rw [row_eq Q m w v P hvP, fix_rank Q w v P hvP]
  refine ⟨h1, ?_⟩
  rw [← h2]
  exact Nat.cast_sub (Finset.card_le_univ P)

end Rows

end HXFLAT
