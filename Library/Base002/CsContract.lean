/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2.CsContract

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
/-- (suggested): every face has at most `dim Δ + 1` vertices. -/
theorem card_le_dim_add_one (Δ : Finset (Finset V)) : ∀ s ∈ Δ, (s.card : ℤ) ≤ dim Δ + 1 := by
  intro s hs
  have h := Finset.le_sup (f := Finset.card) hs
  have h' : (s.card : ℤ) ≤ ((Δ.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast h
  unfold dim
  omega

omit [LinearOrder V] in
/-- (suggested): a nonempty `Δ` has a face with exactly `dim Δ + 1` vertices. -/
theorem exists_card_eq_dim_add_one (Δ : Finset (Finset V)) (h : Δ.Nonempty) :
    ∃ s ∈ Δ, (s.card : ℤ) = dim Δ + 1 := by
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup Δ h Finset.card
  refine ⟨s, hs, ?_⟩
  unfold dim
  rw [heq]
  ring

/-- (suggested): on a `ℤ`-homology `d`-sphere every facet has `d + 1` vertices. -/
theorem card_facet_of_sphere [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) :
    ∀ F ∈ facets Δ, (F.card : ℤ) = d + 1 := by
  intro F hF
  rw [Glue.mem_facets_iff] at hF
  obtain ⟨G, hG, hFG, hGc⟩ := Sphere.sphere_facet Δ d hΔ F hF.1
  rw [hF.2 G hG hFG]
  exact hGc

/-- a face of a `ℤ`-homology `d`-sphere with `d + 1` vertices is a facet. -/
theorem mem_facets_of_card (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d) (F : Finset V)
    (hF : F ∈ Δ) (hc : (F.card : ℤ) = d + 1) : F ∈ facets Δ := by
  rw [Glue.mem_facets_iff]
  refine ⟨hF, fun t ht hFt => ?_⟩
  have h1 := Sphere.sphere_card_le Δ d hΔ t ht
  exact Finset.eq_of_subset_of_card_le hFt (by omega)

/-- if every facet of the homology sphere `Δ` meets `X` in `dim Δ[X] + 1` vertices, then `Δ[X]` is pure
(a facet `s` of `Δ[X]` lies in a facet `F` of `Δ`, and `s = F ∩ X` by maximality) and CM over `ℤ` (RSJ). -/
theorem pure_cm_of_split [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (X : Finset V)
    (hΔ : IsHomologySphere Δ N)
    (hk : ∀ F ∈ facets Δ, ((F ∩ X).card : ℤ) = dim (induced Δ X) + 1) :
    IsPure (induced Δ X) ∧ IsCM (induced Δ X) := by
  constructor
  · intro s hs
    rw [Glue.mem_facets_iff, Glue.mem_induced_iff] at hs
    obtain ⟨⟨hsΔ, hsX⟩, hmax⟩ := hs
    obtain ⟨F, hFΔ, hsF, hFc⟩ := Sphere.sphere_facet Δ N hΔ s hsΔ
    have hFfac := mem_facets_of_card Δ N hΔ F hFΔ hFc
    have hFX : F ∩ X ∈ induced Δ X :=
      Glue.mem_induced_iff.2 ⟨hΔ.1.2 F hFΔ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have hseq : s = F ∩ X := hmax _ hFX (Finset.subset_inter hsF hsX)
    have h1 := hk F hFfac
    rw [hseq]
    omega
  · have hk' : ∀ F ∈ facets Δ, (F ∩ X).card = (induced Δ X).sup Finset.card := by
      intro F hF
      have h1 := hk F hF
      unfold dim at h1
      omega
    exact Glue.rsjProp_of Sphere.sphereFacts
      (fun Δ' d' h' A i => alexander_duality Δ' d' h' A i) Δ N X _ hΔ hk'

theorem colourSphere_isCM' [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1) :
    (IsPure (induced Δ W) ∧ IsCM (induced Δ W)) ∧
      (IsPure (induced Δ Wᶜ) ∧ IsCM (induced Δ Wᶜ)) := by
  have hfac : ∀ F ∈ facets Δ, ((F ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
      ((F ∩ Wᶜ).card : ℤ) = dim (induced Δ Wᶜ) + 1 := by
    intro F hF
    have hFc := card_facet_of_sphere Δ N hΔ F hF
    have hFΔ : F ∈ Δ := (Glue.mem_facets_iff.1 hF).1
    have h1 : F ∩ W ∈ induced Δ W :=
      Glue.mem_induced_iff.2 ⟨hΔ.1.2 F hFΔ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have h2 : F ∩ Wᶜ ∈ induced Δ Wᶜ :=
      Glue.mem_induced_iff.2 ⟨hΔ.1.2 F hFΔ _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have b1 := card_le_dim_add_one _ _ h1
    have b2 := card_le_dim_add_one _ _ h2
    have hsplit := Finset.card_sdiff_add_card_inter F W
    rw [Finset.sdiff_eq_inter_compl] at hsplit
    have hsplit' : ((F ∩ Wᶜ).card : ℤ) + ((F ∩ W).card : ℤ) = (F.card : ℤ) := by
      exact_mod_cast hsplit
    constructor <;> omega
  exact ⟨pure_cm_of_split Δ N W hΔ (fun F hF => (hfac F hF).1),
    pure_cm_of_split Δ N Wᶜ hΔ (fun F hF => (hfac F hF).2)⟩

/-! ## Partial contractions -/

/-- the linear map with prescribed values `g s` on the basis faces `[s]`: `x ↦ ∑ₛ x s • g s`. -/
def faceLin [Fintype V] (g : Finset V → (Finset V → ℤ)) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun x := ∑ s, x s • g s
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

omit [LinearOrder V] in
theorem faceLin_apply [Fintype V] (g : Finset V → (Finset V → ℤ)) (x : Finset V → ℤ) :
    faceLin g x = ∑ s, x s • g s := rfl

/-- `faceLin g [t] = g t`. -/
theorem faceLin_single [Fintype V] (g : Finset V → (Finset V → ℤ)) (t : Finset V) :
    faceLin g (Pi.single t 1) = g t := by
  rw [faceLin_apply, Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs
    rw [Pi.single_apply, ite_eq_right hs, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- a chain is the sum of its coefficients times the basis faces. -/
theorem sum_single [Fintype V] (x : Finset V → ℤ) :
    ∑ s, x s • (Pi.single s 1 : Finset V → ℤ) = x := by
  ext t
  simp [Finset.sum_apply, Pi.single_apply]

/-- the support of a chain of `K` of degree `n`. -/
theorem support_of_mem [Fintype V] {K : Finset (Finset V)} {n : ℤ} {x : Finset V → ℤ}
    (hx : x ∈ supp K ⊓ gradeC V n) {s : Finset V} (hs : x s ≠ 0) :
    s ∈ K ∧ (s.card : ℤ) = n + 1 := by
  rw [Submodule.mem_inf] at hx
  constructor
  · by_contra h
    exact hs ((Bridge.mem_supp_iff K x).1 hx.1 s h)
  · by_contra h
    exact hs ((Bridge.mem_gradeC_iff n x).1 hx.2 s h)

/-- a face of `K` with `n + 1` vertices is a basis chain of `K` of degree `n`. -/
theorem single_mem [Fintype V] (K : Finset (Finset V)) (t : Finset V) (ht : t ∈ K) (n : ℤ)
    (hn : (t.card : ℤ) = n + 1) : (Pi.single t 1 : Finset V → ℤ) ∈ supp K ⊓ gradeC V n := by
  refine Submodule.mem_inf.2 ⟨(Bridge.mem_supp_iff K _).2 fun s hs => ?_,
    (Bridge.mem_gradeC_iff n _).2 fun s hs => ?_⟩
  · have hne : s ≠ t := fun h => hs (h ▸ ht)
    rw [Pi.single_apply, ite_eq_right hne]
  · have hne : s ≠ t := fun h => hs (h ▸ hn)
    rw [Pi.single_apply, ite_eq_right hne]

omit [LinearOrder V] in
/-- if every `g t` is a chain of `K` with `|t| + 1` vertices, `faceLin g` raises the degree by one. -/
theorem faceLin_mem [Fintype V] (K : Finset (Finset V)) (g : Finset V → (Finset V → ℤ))
    (hg : ∀ t, g t ∈ supp K ⊓ gradeC V (t.card : ℤ)) (n : ℤ) (x : Finset V → ℤ)
    (hx : x ∈ gradeC V n) : faceLin g x ∈ supp K ⊓ gradeC V (n + 1) := by
  rw [faceLin_apply]
  refine Submodule.sum_mem _ (fun s _ => ?_)
  by_cases hs : (s.card : ℤ) = n + 1
  · refine Submodule.smul_mem _ _ ?_
    rw [← hs]
    exact hg s
  · rw [(Bridge.mem_gradeC_iff n x).1 hx s hs, zero_smul]
    exact Submodule.zero_mem _

/-- the face equation `∂ (g t) + h_g (∂ [t]) = [t]`. -/
def FaceEq [Fintype V] (g : Finset V → (Finset V → ℤ)) (t : Finset V) : Prop :=
  gbd (g t) + faceLin g (gbd (Pi.single t 1)) = Pi.single t 1

/-- the face equations on the `n`-faces of `K` give `∂ h + h ∂ = id` on the `n`-chains of `K`. -/
theorem chain_eq [Fintype V] (K : Finset (Finset V)) (g : Finset V → (Finset V → ℤ)) (n : ℤ)
    (hface : ∀ t ∈ K, (t.card : ℤ) = n + 1 → FaceEq g t) (x : Finset V → ℤ)
    (hx : x ∈ supp K ⊓ gradeC V n) : gbd (faceLin g x) + faceLin g (gbd x) = x := by
  let L : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) :=
    gbd ∘ₗ faceLin g + faceLin g ∘ₗ gbd - LinearMap.id
  have key : ∀ y : Finset V → ℤ, L y = gbd (faceLin g y) + faceLin g (gbd y) - y := fun y => rfl
  have h0 : L x = 0 := by
    rw [← sum_single x, map_sum]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [map_smul]
    by_cases hxs : x s = 0
    · rw [hxs, zero_smul]
    · obtain ⟨hsK, hsc⟩ := support_of_mem hx hxs
      rw [key, faceLin_single, hface s hsK hsc, sub_self, smul_zero]
  rw [key] at h0
  exact sub_eq_zero.1 h0

/-- (suggested): the basis lift. If `H~_n(K) = 0` and the linear map `f` sends the `n`-chains of `K` to
`n`-cycles of `K`, there is a linear `g` into the `(n + 1)`-chains of `K` with `∂ g = f` on the `n`-chains of `K`
(choose a preimage of `f [s]` for each `n`-face `s`, `g x = ∑ₛ x s • yₛ`). -/
theorem exists_linear_lift [Fintype V] (K : Finset (Finset V)) (n : ℤ) (hK : IsComplex K)
    (hvan : Subsingleton (homology K n)) (f : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ))
    (hf : ∀ x ∈ supp K ⊓ gradeC V n, f x ∈ supp K ⊓ gradeC V n ∧ gbd (f x) = 0) :
    ∃ g : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ), (∀ x, g x ∈ supp K ⊓ gradeC V (n + 1)) ∧
      ∀ x ∈ supp K ⊓ gradeC V n, gbd (g x) = f x := by
  have hlift := ((Bridge.bridgeFacts (V := V)).vanish_iff K n hK).1 hvan
  have hex : ∀ s : Finset V, ∃ y ∈ supp K ⊓ gradeC V (n + 1),
      (s ∈ K → (s.card : ℤ) = n + 1 → gbd y = f (Pi.single s 1)) := by
    intro s
    by_cases hs : s ∈ K ∧ (s.card : ℤ) = n + 1
    · obtain ⟨h1, h2⟩ := hf _ (single_mem K s hs.1 n hs.2)
      obtain ⟨y, hy, hgy⟩ := hlift _ h1 h2
      exact ⟨y, hy, fun _ _ => hgy⟩
    · exact ⟨0, Submodule.zero_mem _, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose y hy hgy using hex
  refine ⟨faceLin y, fun x => ?_, fun x hx => ?_⟩
  · rw [faceLin_apply]
    exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (hy s))
  · rw [faceLin_apply, map_sum]
    conv_rhs => rw [← sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_smul, map_smul]
    by_cases hxs : x s = 0
    · rw [hxs, zero_smul, zero_smul]
    · obtain ⟨hsK, hsc⟩ := support_of_mem hx hxs
      rw [hgy s hsK hsc]

/-- values `g t` on the basis faces satisfying the face equation on every face of `K` with fewer than
`c` vertices and degree below `b` (induction on `c`; the faces with `c` vertices are lifted by
`exists_linear_lift` applied to `f = id - faceLin g ∘ ∂` in degree `c - 1`). -/
theorem exists_faceVals [Fintype V] (K : Finset (Finset V)) (b : ℤ) (hK : IsComplex K)
    (hvan : ∀ j : ℤ, j < b → Subsingleton (homology K j)) (c : ℕ) :
    ∃ g : Finset V → (Finset V → ℤ), (∀ t, g t ∈ supp K ⊓ gradeC V (t.card : ℤ)) ∧
      ∀ t ∈ K, t.card < c → (t.card : ℤ) - 1 < b → FaceEq g t := by
  induction c with
  | zero =>
    exact ⟨fun _ => 0, fun _ => Submodule.zero_mem _, fun t _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ c ih =>
    obtain ⟨g, hg, hface⟩ := ih
    by_cases hcb : (c : ℤ) - 1 < b
    · -- the chain identity one degree down, `c - 2`
      have hchain : ∀ x ∈ supp K ⊓ gradeC V ((c : ℤ) - 2),
          gbd (faceLin g x) + faceLin g (gbd x) = x :=
        chain_eq K g ((c : ℤ) - 2) (fun t ht htc => hface t ht (by omega) (by omega))
      -- `f = id - faceLin g ∘ ∂` maps the `(c - 1)`-chains of `K` to `(c - 1)`-cycles of `K`
      let f : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) := LinearMap.id - faceLin g ∘ₗ gbd
      have hf_apply : ∀ x, f x = x - faceLin g (gbd x) := fun x => rfl
      have hf : ∀ x ∈ supp K ⊓ gradeC V ((c : ℤ) - 1),
          f x ∈ supp K ⊓ gradeC V ((c : ℤ) - 1) ∧ gbd (f x) = 0 := by
        intro x hx
        have hx' := Submodule.mem_inf.1 hx
        have hbx : gbd x ∈ supp K ⊓ gradeC V ((c : ℤ) - 2) := by
          refine Submodule.mem_inf.2 ⟨(Chain.chainFacts (V := V)).gbd_supp K hK x hx'.1, ?_⟩
          refine (Chain.chainFacts (V := V)).gbd_grade _ x ?_
          have e : (c : ℤ) - 2 + 1 = (c : ℤ) - 1 := by ring
          rw [e]
          exact hx'.2
        have hh := faceLin_mem K g hg ((c : ℤ) - 2) (gbd x) (Submodule.mem_inf.1 hbx).2
        have e : (c : ℤ) - 2 + 1 = (c : ℤ) - 1 := by ring
        rw [e] at hh
        refine ⟨?_, ?_⟩
        · rw [hf_apply]
          exact Submodule.sub_mem _ hx hh
        · have h1 := hchain (gbd x) hbx
          rw [(Chain.chainFacts (V := V)).gbd_gbd x, map_zero, add_zero] at h1
          rw [hf_apply, map_sub, h1, sub_self]
      obtain ⟨G, hGmem, hGbd⟩ :=
        exists_linear_lift K ((c : ℤ) - 1) hK (hvan _ hcb) f hf
      let g' : Finset V → (Finset V → ℤ) := fun t => if t.card = c then G (Pi.single t 1) else g t
      -- `faceLin g'` and `faceLin g` agree on chains of degree other than `c - 1`
      have hagree : ∀ (m : ℤ) (x : Finset V → ℤ), x ∈ gradeC V m → m + 1 ≠ (c : ℤ) →
          faceLin g' x = faceLin g x := by
        intro m x hx hm
        rw [faceLin_apply, faceLin_apply]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        by_cases hs : s.card = c
        · rw [(Bridge.mem_gradeC_iff m x).1 hx s (by omega), zero_smul, zero_smul]
        · simp only [g', ite_eq_right hs]
      have hbs : ∀ t : Finset V, gbd (Pi.single t 1) ∈ gradeC V ((t.card : ℤ) - 2) := by
        intro t
        refine (Chain.chainFacts (V := V)).gbd_grade _ _ ?_
        refine (Bridge.mem_gradeC_iff _ _).2 fun s hs => ?_
        have hne : s ≠ t := fun h => hs (by rw [h]; ring)
        rw [Pi.single_apply, ite_eq_right hne]
      refine ⟨g', fun t => ?_, fun t htK htc htb => ?_⟩
      · by_cases ht : t.card = c
        · simp only [g', ite_eq_left ht]
          have h1 := hGmem (Pi.single t 1)
          have e : (c : ℤ) - 1 + 1 = (t.card : ℤ) := by rw [ht]; ring
          rwa [e] at h1
        · simp only [g', ite_eq_right ht]
          exact hg t
      · rcases (show t.card < c ∨ t.card = c by omega) with hlt | heq
        · have h1 : g' t = g t := by simp only [g', ite_eq_right (Nat.ne_of_lt hlt)]
          have h2 : faceLin g' (gbd (Pi.single t 1)) = faceLin g (gbd (Pi.single t 1)) :=
            hagree _ _ (hbs t) (by omega)
          unfold FaceEq
          rw [h1, h2]
          exact hface t htK hlt htb
        · have h1 : g' t = G (Pi.single t 1) := by simp only [g', ite_eq_left heq]
          have h2 : faceLin g' (gbd (Pi.single t 1)) = faceLin g (gbd (Pi.single t 1)) :=
            hagree _ _ (hbs t) (by omega)
          have h3 := hGbd (Pi.single t 1) (single_mem K t htK _ (by rw [heq]; ring))
          unfold FaceEq
          rw [h1, h2, h3, hf_apply, sub_add_cancel]
    · refine ⟨g, hg, fun t ht htc htb => ?_⟩
      rcases (show t.card < c ∨ t.card = c by omega) with hlt | heq
      · exact hface t ht hlt htb
      · exfalso
        rw [heq] at htb
        exact hcb htb

/-- partial contractions exist below the first non-vanishing degree. -/
theorem contractProp [Fintype V] : ContractProp V := by
  intro K b hK hvan
  obtain ⟨g, hg, hface⟩ := exists_faceVals K b hK hvan (Fintype.card V + 1)
  refine ⟨faceLin g, fun n x hx => faceLin_mem K g hg n x (Submodule.mem_inf.1 hx).2,
    fun n x hn hx => ?_⟩
  exact chain_eq K g n (fun t ht htc => hface t ht
    (by have := Finset.card_le_univ t; omega) (by omega)) x hx

end F2.CsContract
