/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.GenFac

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace Jv72

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

open Classical

/-- The vertex of `CPF` over the root `a` at the point `σ(u) x_a`. -/
noncomputable def vx (Q : CoxFactor) (a : Q.B →₀ ℝ) (u : Q.G) : CPFVtx Q.B :=
  ⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a)⟩

/-- `act` moves the point: `w . (a, σ(u) x_a) = (a, σ(w u) x_a)`. -/
theorem act_vx (Q : CoxFactor) (w : Q.G) (a : Q.B →₀ ℝ) (u : Q.G) :
    act Q.cs w (vx Q a u) = vx Q a (w * u) := by
  show (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs w
      (F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a))⟩ : CPFVtx Q.B) =
    ⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs (w * u) (xv Q.chi a)⟩
  rw [F16.Glue.geometricRepresentation_mul_apply]

/-- The face over `f` at `u` is a face of `CPF`. -/
theorem face_mem_cpf (Q : CoxFactor) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (u : Q.G) :
    f.image (fun a => vx Q a u) ∈ cpf Q.cs Q.chi := by
  rw [F16.CpfApi.mem_cpf_iff]
  exact ⟨f, hf, u, fun v => Finset.mem_image⟩

/-- A root-keeping simplicial automorphism moves the face over `f` at `u` to the face over `f` at some `u'`. -/
theorem exists_phi (Q : CoxFactor) (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hr : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = v.root) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) (u : Q.G) : ∃ u' : Q.G, ∀ b ∈ f, L (vx Q b u) = vx Q b u' := by
  have hS : f.image (fun a => vx Q a u) ∈ cpf Q.cs Q.chi := face_mem_cpf Q hf u
  have hsub : f.image (fun a => vx Q a u) ⊆ verts (cpf Q.cs Q.chi) := fun v hv =>
    F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hS hv
  have himg := (hL.2 _ hsub).1 hS
  obtain ⟨g, -, u', h⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).1 himg
  refine ⟨u', fun b hb => ?_⟩
  have hbS : vx Q b u ∈ f.image (fun a => vx Q a u) := Finset.mem_image_of_mem _ hb
  obtain ⟨a, -, hav⟩ := (h _).1 (Finset.mem_image_of_mem L hbS)
  have hab : a = b := by
    have := hr _ (hsub hbS)
    rw [← hav] at this
    exact this
  subst hab
  exact hav.symm

/-- A reflection is not the identity. -/
theorem refl_ne_one (Q : CoxFactor) {t : Q.G} (ht : Q.cs.IsReflection t) : t ≠ 1 := by
  rintro rfl
  obtain ⟨k, hk⟩ := ht.odd_length
  rw [Q.cs.length_one] at hk
  omega

/-- let `f` be a facet, `L` a simplicial automorphism of `CPF` and `φ` with `L` sending the face
over `f` at `u` to the face over `f` at `φ u` for every `u`. For a ridge reflection `t = t_{f,a}` of `f` (the stabiliser
of the points `x_b`, `b ∈ f - a`, is `{1, t}`) one has `φ (u t) = φ u t`: the two faces over `u` and `u t` share the
vertices over `f - a`, and `L` is injective on vertices, so `φ u⁻¹ φ (u t)` is a nontrivial element of that stabiliser. -/
theorem phi_mul_refl (Q : CoxFactor) (L : CPFVtx Q.B → CPFVtx Q.B)
    (hL : IsSimpAut (cpf Q.cs Q.chi) L) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) (hcard : f.card = Fintype.card Q.B)
    (φ : Q.G → Q.G) (hφ : ∀ u : Q.G, ∀ b ∈ f, L (vx Q b u) = vx Q b (φ u))
    {a : Q.B →₀ ℝ} (ha : a ∈ f) {t : Q.G} (htR : Q.cs.IsReflection t)
    (htU : ∀ u : Q.G, ((∀ b ∈ f.erase a,
        F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi b) = xv Q.chi b) ↔ (u = 1 ∨ u = t)))
    (u : Q.G) : φ (u * t) = φ u * t := by
  have hfa : f ⊆ aPos Q.cs := ((F16.CpfApi.mem_gammaC_iff Q.chi f).1 hf).1
  have hinj : Set.InjOn L ↑(verts (cpf Q.cs Q.chi)) := hL.1.injOn
  have htfix : ∀ b ∈ f.erase a,
      F16.CoxeterSystem.geometricRepresentation Q.cs t (xv Q.chi b) = xv Q.chi b :=
    (htU t).2 (Or.inr rfl)
  have h1 : ∀ b ∈ f.erase a, vx Q b (φ (u * t)) = vx Q b (φ u) := by
    intro b hb
    have hbf : b ∈ f := Finset.mem_of_mem_erase hb
    have e1 : vx Q b (u * t) = vx Q b u := by
      show (⟨b, F16.CoxeterSystem.geometricRepresentation Q.cs (u * t) (xv Q.chi b)⟩ : CPFVtx Q.B) =
        ⟨b, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi b)⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, htfix b hb]
    rw [← hφ (u * t) b hbf, e1, hφ u b hbf]
  have hw : ∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation Q.cs
      ((φ u)⁻¹ * φ (u * t)) (xv Q.chi b) = xv Q.chi b := by
    intro b hb
    have e : F16.CoxeterSystem.geometricRepresentation Q.cs (φ (u * t)) (xv Q.chi b) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (φ u) (xv Q.chi b) := congrArg CPFVtx.pt (h1 b hb)
    rw [F16.Glue.geometricRepresentation_mul_apply, e]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs (φ u) _
  rcases (htU _).1 hw with hw1 | hw1
  · exfalso
    have hq : φ (u * t) = φ u := (inv_mul_eq_one.1 hw1).symm
    have hmem1 : vx Q a (u * t) ∈ verts (cpf Q.cs Q.chi) :=
      F44.Vert.mk_mem_verts Q.cs Q.chi (hfa ha) (u * t)
    have hmem2 : vx Q a u ∈ verts (cpf Q.cs Q.chi) := F44.Vert.mk_mem_verts Q.cs Q.chi (hfa ha) u
    have e2 : L (vx Q a (u * t)) = L (vx Q a u) := by
      rw [hφ (u * t) a ha, hφ u a ha, hq]
    have e3 : vx Q a (u * t) = vx Q a u := hinj (Finset.mem_coe.2 hmem1) (Finset.mem_coe.2 hmem2) e2
    have e4 : F16.CoxeterSystem.geometricRepresentation Q.cs t (xv Q.chi a) = xv Q.chi a := by
      have e5 : F16.CoxeterSystem.geometricRepresentation Q.cs (u * t) (xv Q.chi a) =
          F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a) := congrArg CPFVtx.pt e3
      rw [F16.Glue.geometricRepresentation_mul_apply] at e5
      exact F16.Glue.geometricRepresentation_apply_injective Q.cs u e5
    have hall : ∀ b ∈ f,
        F16.CoxeterSystem.geometricRepresentation Q.cs t (xv Q.chi b) = xv Q.chi b := by
      intro b hb
      by_cases hba : b = a
      · subst hba
        exact e4
      · exact htfix b (Finset.mem_erase.2 ⟨hba, hb⟩)
    exact refl_ne_one Q htR ((F60.StabFac.cluster_stab_fac Q f hf hcard).1 t hall)
  · exact inv_mul_eq_iff_eq_mul.1 hw1

/-- Equivariance under the generators of a generating set gives equivariance under every element. -/
theorem closure_equivariant {G : Type*} [Group G] (φ : G → G) (S : Set G)
    (hgen : Subgroup.closure S = ⊤) (hS : ∀ t ∈ S, ∀ u, φ (u * t) = φ u * t) :
    ∀ x u, φ (u * x) = φ u * x := by
  intro x
  have hx : x ∈ Subgroup.closure S := by
    rw [hgen]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem t ht => exact hS t ht
  | one => intro u; rw [mul_one, mul_one]
  | mul x y _ _ hx hy =>
    intro u
    rw [← mul_assoc u x y, hy (u * x), hx u, mul_assoc]
  | inv x _ hx =>
    intro u
    have h := hx (u * x⁻¹)
    rw [inv_mul_cancel_right] at h
    exact eq_mul_inv_of_mul_eq h.symm

/-- `L` acts on every facet as the left translation by one element `q`. -/
theorem exists_q (Q : CoxFactor) (L : CPFVtx Q.B → CPFVtx Q.B)
    (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hr : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = v.root) {f : Finset (Q.B →₀ ℝ)}
    (hf : f ∈ gammaC Q.chi) (hcard : f.card = Fintype.card Q.B) :
    ∃ q : Q.G, ∀ u : Q.G, ∀ b ∈ f, L (vx Q b u) = vx Q b (q * u) := by
  choose φ hφ using fun u => exists_phi Q L hL hr hf u
  have hgen := (F60.StabFac.ridge_gen_fac Q f hf hcard).trans (F60.GenFac.gen_fac Q f hf hcard)
  have hall := closure_equivariant φ _ hgen (by
    intro t ht u
    obtain ⟨a, ha, htR, htU⟩ := ht
    exact phi_mul_refl Q L hL hf hcard φ hφ ha htR htU u)
  refine ⟨φ 1, fun u b hb => ?_⟩
  rw [hφ u b hb]
  have h := hall u 1
  rw [one_mul] at h
  rw [h]

/-- A central reflection of an irreducible factor of rank at least two does not exist. -/
theorem central_reflection_false (Q : CoxFactor) (h2 : 2 ≤ Fintype.card Q.B) {t : Q.G}
    (ht : Q.cs.IsReflection t) (hc : ∀ u : Q.G, u * t = t * u) : False := by
  obtain ⟨w, i, rfl⟩ := ht
  have hs : Q.cs.simple i = w * Q.cs.simple i * w⁻¹ := by
    have h := hc w⁻¹
    calc Q.cs.simple i = w⁻¹ * (w * Q.cs.simple i * w⁻¹) * w := by group
      _ = (w * Q.cs.simple i * w⁻¹) * w⁻¹ * w := by rw [h]
      _ = w * Q.cs.simple i * w⁻¹ := by group
  have hcomm : ∀ j, Q.cs.simple j * Q.cs.simple i = Q.cs.simple i * Q.cs.simple j := by
    intro j
    have h := hc (Q.cs.simple j)
    rw [← hs] at h
    exact h
  have key : ∀ k l : Q.B, k ≠ l → Q.cs.simple k * Q.cs.simple l = Q.cs.simple l * Q.cs.simple k →
      Q.M k l = 2 := by
    intro k l hkl hkc
    have h1 : orderOf (Q.cs.simple k * Q.cs.simple l) = Q.M k l :=
      F16.Glue.orderOf_simple_mul_simple Q.cs k l
    have h2' : (Q.cs.simple k * Q.cs.simple l) ^ 2 = 1 := by
      have e1 := Q.cs.simple_mul_simple_self k
      have e2 := Q.cs.simple_mul_simple_self l
      calc (Q.cs.simple k * Q.cs.simple l) ^ 2
          = Q.cs.simple k * (Q.cs.simple l * Q.cs.simple k) * Q.cs.simple l := by
            rw [pow_two]
            simp only [mul_assoc]
        _ = Q.cs.simple k * (Q.cs.simple k * Q.cs.simple l) * Q.cs.simple l := by rw [← hkc]
        _ = (Q.cs.simple k * Q.cs.simple k) * (Q.cs.simple l * Q.cs.simple l) := by
            simp only [mul_assoc]
        _ = 1 := by rw [e1, e2, one_mul]
    have h3 : orderOf (Q.cs.simple k * Q.cs.simple l) ∣ 2 := orderOf_dvd_of_pow_eq_one h2'
    have h4 : orderOf (Q.cs.simple k * Q.cs.simple l) ≠ 1 := by
      intro h
      rw [orderOf_eq_one_iff] at h
      have h5 : Q.cs.simple l = (Q.cs.simple k)⁻¹ := eq_inv_of_mul_eq_one_right h
      rw [Q.cs.inv_simple] at h5
      exact hkl (F16.Glue.simple_injective Q.cs h5).symm
    rw [← h1]
    rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h | h
    · exact absurd h h4
    · exact h
  have hM : ∀ j, j ≠ i → Q.M i j = 2 ∧ Q.M j i = 2 := by
    intro j hj
    exact ⟨key i j (Ne.symm hj) (hcomm j).symm, key j i hj (hcomm j)⟩
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  obtain ⟨p⟩ := Q.irr.2.preconnected i j
  cases p with
  | nil => exact hj rfl
  | @cons _ k _ hadj p' =>
    rw [coxeterGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hik, hr | hr⟩ := hadj
    · exact hr (hM k (Ne.symm hik)).1
    · exact hr (hM k (Ne.symm hik)).2

/-- Two facets of cardinality `n` sharing `n - 1` elements differ in one element: all the other elements of `f`
lie in `f'`. (The decidability instance is a plain implicit argument: it is taken from the hypothesis.) -/
theorem inter_ne_mem {α : Type*} {inst : DecidableEq α} {f f' : Finset α} {n : ℕ} (hf : f.card = n)
    (hadj : (f ∩ f').card + 1 = n) : ∃ a ∈ f, ∀ b ∈ f, b ≠ a → b ∈ f' := by
  have h1 : (f \ f').card = 1 := by
    have := Finset.card_sdiff_add_card_inter f f'
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have haf : a ∈ f \ f' := by
    rw [ha]
    exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.1 haf).1, fun b hbf hba => ?_⟩
  by_contra hbf'
  have hb : b ∈ f \ f' := Finset.mem_sdiff.2 ⟨hbf, hbf'⟩
  rw [ha, Finset.mem_singleton] at hb
  exact hba hb

/-- Two adjacent facets (sharing a ridge) carry the same translation. -/
theorem q_eq_of_adj (Q : CoxFactor) (h2 : 2 ≤ Fintype.card Q.B) (L : CPFVtx Q.B → CPFVtx Q.B)
    {f f' : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (hcard : f.card = Fintype.card Q.B)
    (hadj : ∃ a ∈ f, ∀ b ∈ f, b ≠ a → b ∈ f') {q q' : Q.G}
    (hq : ∀ u : Q.G, ∀ b ∈ f, L (vx Q b u) = vx Q b (q * u))
    (hq' : ∀ u : Q.G, ∀ b ∈ f', L (vx Q b u) = vx Q b (q' * u)) : q = q' := by
  obtain ⟨a, ha, hinter⟩ := hadj
  obtain ⟨t, htR, htU⟩ := (F60.StabFac.cluster_stab_fac Q f hf hcard).2 a ha
  have hz : ∀ u : Q.G, (q * u)⁻¹ * (q' * u) = 1 ∨ (q * u)⁻¹ * (q' * u) = t := by
    intro u
    refine (htU _).1 (fun b hb => ?_)
    have hb1 := Finset.mem_erase.1 hb
    have e : vx Q b (q * u) = vx Q b (q' * u) := by
      rw [← hq u b hb1.2, hq' u b (hinter b hb1.2 hb1.1)]
    have e' : F16.CoxeterSystem.geometricRepresentation Q.cs (q * u) (xv Q.chi b) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (q' * u) (xv Q.chi b) := congrArg CPFVtx.pt e
    rw [F16.Glue.geometricRepresentation_mul_apply, ← e']
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs (q * u) _
  by_contra hne
  have hzt : ∀ u : Q.G, (q * u)⁻¹ * (q' * u) = t := by
    intro u
    rcases hz u with h | h
    · exact absurd (mul_right_cancel (inv_mul_eq_one.1 h)) hne
    · exact h
  have hc : ∀ u : Q.G, u * t = t * u := by
    intro u
    have h1 := hzt u
    have h0 := hzt 1
    have e1 : (q * u)⁻¹ * (q' * u) = u⁻¹ * ((q * 1)⁻¹ * (q' * 1)) * u := by group
    rw [e1, h0] at h1
    calc u * t = u * (u⁻¹ * t * u) := by rw [h1]
      _ = t * u := by group
  exact central_reflection_false Q h2 htR hc

/-- One translation `q` serves every facet. -/
theorem exists_q_all (Q : CoxFactor) (h2 : 2 ≤ Fintype.card Q.B) (L : CPFVtx Q.B → CPFVtx Q.B)
    (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hr : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = v.root) :
    ∃ q : Q.G, ∀ f ∈ gammaC Q.chi, f.card = Fintype.card Q.B →
      ∀ u : Q.G, ∀ b ∈ f, L (vx Q b u) = vx Q b (q * u) := by
  obtain ⟨hneg, hnegc⟩ := F60.Rot.negSimple_mem_gammaC Q.cs Q.chi
  obtain ⟨q0, hq0⟩ := exists_q Q L hL hr hneg hnegc
  refine ⟨q0, fun f hf hfc => ?_⟩
  have hrt := F60.Sconn.gamma_strongConn Q.cs Q.chi _ hneg f hf hnegc hfc
  revert hf hfc
  induction hrt with
  | refl => intro _ _; exact hq0
  | @tail b c hab hbc ih =>
    obtain ⟨hb, hc, hbcard, hccard, hadj⟩ := hbc
    intro _ _
    obtain ⟨qc, hqc⟩ := exists_q Q L hL hr hc hccard
    have hqq : q0 = qc :=
      q_eq_of_adj Q h2 L hb hbcard (inter_ne_mem hbcard hadj) (ih hb hbcard) hqc
    subst hqq
    exact hqc

end Internal

section Exports

theorem jv72 : ∀ (Q' : CoxFactor), 2 ≤ Fintype.card Q'.B → ∀ L' : CPFVtx Q'.B → CPFVtx Q'.B,
      IsSimpAut (cpf Q'.cs Q'.chi) L' → (∀ v ∈ verts (cpf Q'.cs Q'.chi), (L' v).root = v.root) →
        ∃ q : Q'.G, ∀ v ∈ verts (cpf Q'.cs Q'.chi), L' v = act Q'.cs q v := by
  intro Q h2 L hL hr
  obtain ⟨q, hq⟩ := exists_q_all Q h2 L hL hr
  refine ⟨q, fun v hv => ?_⟩
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv
  obtain ⟨-, g, hg, hvg, hgc⟩ := F60.Gamma.gamma_pure Q.cs Q.chi {v.root}
    (F44.Vert.singleton_mem_gammaC Q.cs Q.chi ha)
  have h1 := hq g hg hgc u v.root (hvg (Finset.mem_singleton_self _))
  obtain ⟨r, p⟩ := v
  have hu' : p = F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi r) := hu
  subst hu'
  show L (vx Q r u) = act Q.cs q (vx Q r u)
  rw [act_vx]
  exact h1

end Exports

end Jv72

end F60
