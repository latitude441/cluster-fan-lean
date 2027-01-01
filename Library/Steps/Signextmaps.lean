/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotcm
public import Library.Steps.Ltj
public import Library.Base074.Disch
public import Library.Base074.Main
public import Library.Steps.Fanpairs
public import Library.Steps.L90sph
public import Library.Steps.Fanreal
public import Library.Base027.Glue
public import Library.Base073.Dom
public import Library.Tools038.Main
public import Library.Base024.OptCplx
public import Library.Base011.Iso
public import Library.Steps.Fanind
public import Library.Base059.OppAux
public import Library.Base028.SwapXOpt
public import Library.Base049.OptColind
public import Library.Base041.Bridge
public import Library.Steps.Fanperm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ### Part SXA -/

namespace SGX
open F1 F16 F74

section Euler
private theorem rank_middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : g.comp f = 0) :
    Module.finrank ℤ (g.ker ⧸ f.range.comap g.ker.subtype) +
        (Module.finrank ℤ f.range + Module.finrank ℤ g.range) = Module.finrank ℤ B := by
  have hle := LinearMap.range_le_ker_iff.mpr h
  have h₁ := (f.range.comap g.ker.subtype).finrank_quotient_add_finrank
  have h₂ := g.ker.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h₁
  rw [g.quotKerEquivRange.finrank_eq] at h₂
  omega

private theorem alternating_boundary_sum (r : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (r k + r (k + 1))) =
      r 0 - (-1 : ℤ) ^ m * r m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem euler_rank_sum {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) (h r : ℕ → ℤ) (h₀ : r 0 = 0) (h₁ : r (N + 1) = 0)
    (hcard : ∀ k : ℕ, ((faces X ((k : ℤ) - 1)).card : ℤ) = h k + (r k + r (k + 1))) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) := by
  have hm : ∀ s ∈ X, s.card ∈ Finset.range (N + 1) :=
    fun s hs => Finset.mem_range.mpr (by have := hN s hs; omega)
  have hsum : (∑ s ∈ X, (-1 : ℤ) ^ s.card) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * ((faces X ((k : ℤ) - 1)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hm (fun k => (-1 : ℤ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hf : X.filter (fun s => s.card = k) = faces X ((k : ℤ) - 1) := by
      unfold faces
      apply Finset.filter_congr
      intro s _
      omega
    rw [hf]
  have hadd :
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (h k + (r k + r (k + 1)))) =
        (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) +
          ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (r k + r (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  calc
    LCTRE.rchi X = -(∑ s ∈ X, (-1 : ℤ) ^ s.card) := by
      simp [LCTRE.rchi, Finset.sum_neg_distrib]
    _ = _ := by
      rw [hsum]
      simp_rw [hcard]
      rw [hadd, alternating_boundary_sum, h₀, h₁, mul_zero, sub_zero, add_zero]

private theorem no_faces_above {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) : IsEmpty (faces X (N : ℤ)) := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  obtain ⟨hX, hc⟩ := (F1.Sphere.mem_faces X (N : ℤ) s).mp hs
  have := hN s hX
  omega

theorem euler_homology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (homology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (bd X ((k : ℤ) - 1) ((k : ℤ) - 2)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : bd X (-1) (-2) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (bd X (-1) (-2)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : bd X (N : ℤ) (((N + 1 : ℕ) : ℤ) - 2) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (bd X n (n - 1)).comp (bd X (n + 1) n) = 0 :=
    LinearMap.ext fun x => F8.BR.bdBd X hX.2 (n + 1) n (n - 1) x
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Chains X n) = (faces X n).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (homology X n) : ℤ) +
    ((Module.finrank ℤ (bd X n (n - 1)).range : ℤ) +
      (Module.finrank ℤ (bd X (n + 1) n).range : ℤ))
  change Module.finrank ℤ (homology X n) +
    (Module.finrank ℤ (bd X (n + 1) n).range + Module.finrank ℤ (bd X n (n - 1)).range) =
    (faces X n).card at h
  omega
theorem rchi_mod {V : Type} (X : Finset (Finset V)) : ((LCTRE.rchi X : ℤ) : ZMod 2) = (X.card : ZMod 2) := by
  unfold LCTRE.rchi
  push_cast
  have h1 : (-1 : ZMod 2) = 1 := by decide
  simp [h1]

theorem sphere_odd {V : Type} [LinearOrder V] (Ψ : Finset (Finset V)) (N : ℤ) (h : IsHomologySphere Ψ N) : (Ψ.card : ZMod 2) = 1 := by
  have hle := F1.Sphere.sphere_card_le Ψ N h
  have h0 : (∅ : Finset V) ∈ Ψ := h.1.1
  have hN : 0 ≤ N + 1 := by have := hle ∅ h0; simp at this; omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hN
  have h1 := euler_homology Ψ h.1 n (fun s hs => by have := hle s hs; omega)
  have h2 : ∀ k ∈ Finset.range (n + 1), (Module.finrank ℤ (homology Ψ ((k : ℤ) - 1)) : ℤ) = if k = n then 1 else 0 := by
    intro k _
    have h3 := h.2 ∅ h0 ((k : ℤ) - 1)
    rw [F1.Sphere.link_empty] at h3
    split_ifs with hk
    · obtain ⟨e⟩ := h3.1 (by rw [hk]; simp; omega)
      rw [e.finrank_eq]; simp
    · have := h3.2 (by simp; omega)
      rw [Module.finrank_zero_of_subsingleton]; rfl
  rw [Finset.sum_congr rfl fun k hk => by rw [h2 k hk]] at h1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true] at h1
  rw [← rchi_mod, h1]
  push_cast
  have h1 : (-1 : ZMod 2) = 1 := by decide
  simp [h1]

theorem above_odd {V : Type} [LinearOrder V] (Ψ : Finset (Finset V)) (N : ℤ) (h : IsHomologySphere Ψ N) {s : Finset V} (hs : s ∈ Ψ) :
    ((Ψ.filter fun t => s ⊆ t).card : ZMod 2) = 1 := by
  rw [← sphere_odd _ _ (F1.Sphere.sphere_link Ψ N s h hs)]
  congr 1
  refine Finset.card_bij' (fun t _ => t \ s) (fun t _ => t ∪ s) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    unfold link
    exact Finset.mem_filter.2 ⟨h.1.2 t h1 _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h2]; exact h1⟩
  · intro t ht
    unfold link at ht
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨h3, Finset.subset_union_right⟩
  · intro t ht
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.1 ht).2
  · intro t ht
    unfold link at ht
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint h2

end Euler

section Orbit
attribute [local instance] F16.AtomOf.linearOrder
variable {ι : Type} [LinearOrder ι] {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ρ : ι → U} {Φ : Finset (Finset ι)}

/-- the orbit complex of a map is a homology sphere -/
theorem orbit_sphere (hF : IsCompleteFan ⊤ ρ Φ) {θ : ι → ι} {L : U →ₗ[ℝ] U} (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (θ a) = L (ρ a)) (hΦ : ∀ c ∈ Φ, c.image θ ∈ Φ) :
    IsHomologySphere (ROTCM.orbitS Φ {θ}) ((Module.finrank ℝ ↥(LinearMap.ker (L - 1)) : ℤ) - 1) := by
  have h := ROTCM.traceS hF {(θ, L)} (by rintro p rfl; exact hρ) (by rintro p rfl; exact hΦ)
  rw [Set.image_singleton, Set.image_singleton] at h
  have e : (⊤ ⊓ ⨅ σ ∈ ({L} : Set (U →ₗ[ℝ] U)), LinearMap.ker (σ - 1)) = LinearMap.ker (L - 1) := by simp
  have h2 := F74.Disch.fanSphere U _ _ _ _ h
  rwa [e] at h2

theorem orbit_sub (hcx : IsComplex Φ) {θ : ι → ι} {S T : Finset (AtomOf ι)} (hS : S ∈ ROTCM.orbitS Φ {θ}) (hT : T ∈ ROTCM.orbitS Φ {θ})
    (h : S.biUnion AtomOf.val ⊆ T.biUnion AtomOf.val) : S ⊆ T := by
  intro A hA
  have h1 := ROTCM.atom_val ((ROTCM.mem_orbitS.1 hS).1 hA)
  obtain ⟨v, hv⟩ := (ROTCM.mem_atomsS.1 h1).2.1
  obtain ⟨A', hA', hv'⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨A, hA, hv⟩))
  have h2 := ROTCM.atom_val ((ROTCM.mem_orbitS.1 hT).1 hA')
  have h3 := ROTCM.atomS_eq hcx h1 h2 hv hv'
  have : A = A' := by cases A; cases A'; simp only at h3; rw [h3]
  rwa [this]

/-- each invariant face lies in an odd number of invariant faces -/
theorem inv_odd (hF : IsCompleteFan ⊤ ρ Φ) {θ : ι → ι} {L : U →ₗ[ℝ] U} (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (θ a) = L (ρ a)) (hΦ : ∀ c ∈ Φ, c.image θ ∈ Φ)
    {G : Finset ι} (hG : G ∈ Φ) (hθ : G.image θ = G) : ((Φ.filter fun H => H.image θ = H ∧ G ⊆ H).card : ZMod 2) = 1 := by
  obtain ⟨S, hS, hSG⟩ := ROTCM.exists_face hF.1 hG (ROTCM.inv_singleton.2 hθ)
  rw [← above_odd _ _ (orbit_sphere hF hρ hΦ) hS]
  congr 1
  symm
  refine Finset.card_bij (fun T _ => T.biUnion AtomOf.val) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    have h3 := ROTCM.mem_orbitS.1 h1
    exact Finset.mem_filter.2 ⟨h3.2, ROTCM.inv_singleton.1 (ROTCM.union_inv h3.1), by rw [← hSG]; exact Finset.biUnion_subset_biUnion_of_subset_left _ h2⟩
  · intro T hT T' hT' h
    exact Finset.Subset.antisymm (orbit_sub hF.1 (Finset.mem_filter.1 hT).1 (Finset.mem_filter.1 hT').1 (le_of_eq h))
      (orbit_sub hF.1 (Finset.mem_filter.1 hT').1 (Finset.mem_filter.1 hT).1 (le_of_eq h.symm))
  · intro H hH
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hH
    obtain ⟨T, hT, hTH⟩ := ROTCM.exists_face hF.1 h1 (ROTCM.inv_singleton.2 h2)
    exact ⟨T, Finset.mem_filter.2 ⟨hT, orbit_sub hF.1 hS hT (by rw [hSG, hTH]; exact h3)⟩, hTH⟩

end Orbit

section Count
variable {ι : Type} [DecidableEq ι] {Φ : Finset (Finset ι)} {θ : ι → ι} {col : ι → Bool}

theorem inv_sdiff {s t : Finset ι} (hs : s.image θ = s) (ht : t.image θ = t) (h : t ⊆ s) : (s \ t).image θ = s \ t := by
  have hinj : Set.InjOn θ s := Finset.card_image_iff.1 (by rw [hs])
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
    refine Finset.mem_sdiff.2 ⟨hs ▸ Finset.mem_image_of_mem _ h1, fun h3 => h2 ?_⟩
    rw [← ht] at h3
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 h3
    rwa [← hinj (h hz) h1 hzy]
  · intro hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    rw [← hs] at h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hy, fun h3 => h2 (ht ▸ Finset.mem_image_of_mem _ h3)⟩)

theorem inv_col {s : Finset ι} (hcol : ∀ v, col (θ v) = col v) (hs : s.image θ = s) (b : Bool) : (s.filter fun v => col v = b).image θ = s.filter fun v => col v = b := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨hs ▸ Finset.mem_image_of_mem _ h1, by rw [hcol]; exact h2⟩
  · intro hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    rw [← hs] at h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, by rw [← hcol]; exact h2⟩)

/-- the invariant subsets of an invariant set: their number is even if the set is not empty, and 1 if it is empty -/
theorem inv_subsets {K : Finset ι} (hK : K.image θ = K) : ((K.powerset.filter fun A => A.image θ = A).card : ZMod 2) = if K = ∅ then 1 else 0 := by
  split_ifs with h
  · subst h; rw [Finset.powerset_empty, Finset.filter_singleton, if_pos hK]; simp
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun A _ => K \ A) ?_ ?_ ?_ ?_
    · intro A _; decide
    · intro A hA _ hE
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 h
      by_cases hxA : x ∈ A
      · have := hE ▸ hxA; exact (Finset.mem_sdiff.1 this).2 hxA
      · exact hxA (hE ▸ Finset.mem_sdiff.2 ⟨hx, hxA⟩)
    · intro A hA
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, inv_sdiff hK h2 (Finset.mem_powerset.1 h1)⟩
    · intro A hA
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)

/-- the set of the invariant sets of vertices of one colour that extend `F` -/
def ext1 (Φ : Finset (Finset ι)) (θ : ι → ι) (col : ι → Bool) (b : Bool) (F : Finset ι) : Finset (Finset ι) :=
  Φ.filter fun A => A.image θ = A ∧ (∀ v ∈ A, col v = b) ∧ Disjoint A F ∧ F ∪ A ∈ Φ

theorem ext_parity (hcx : IsComplex Φ) (hcol : ∀ v, col (θ v) = col v) (hodd : ∀ G ∈ Φ, G.image θ = G → ((Φ.filter fun H => H.image θ = H ∧ G ⊆ H).card : ZMod 2) = 1)
    {F : Finset ι} (hF : F ∈ Φ) (hθ : F.image θ = F) (b : Bool) : ((ext1 Φ θ col b F).card : ZMod 2) = ((ext1 Φ θ col (!b) F).card : ZMod 2) := by
  set S := ext1 Φ θ col b F with hS
  set T := Φ.filter fun H => H.image θ = H ∧ F ⊆ H with hT
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) (fun A H => A ⊆ H)
  have key2 := congrArg (Nat.cast : ℕ → ZMod 2) key
  rw [Nat.cast_sum, Nat.cast_sum] at key2
  have h1 : ∀ A ∈ S, ((T.bipartiteAbove (fun A H => A ⊆ H) A).card : ZMod 2) = 1 := by
    intro A hA
    obtain ⟨a1, a2, a3, a4, a5⟩ := Finset.mem_filter.1 hA
    rw [← hodd (F ∪ A) a5 (by rw [Finset.image_union, hθ, a2])]
    congr 2
    ext H
    simp only [Finset.bipartiteAbove, Finset.mem_filter, hT, Finset.union_subset_iff, and_assoc]
  have h2 : ∀ H ∈ T, ((S.bipartiteBelow (fun A H => A ⊆ H) H).card : ZMod 2) = if (H \ F).filter (fun v => col v = b) = ∅ then 1 else 0 := by
    intro H hH
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hH
    rw [← inv_subsets (inv_col hcol (inv_sdiff b2 hθ b3) b)]
    congr 2
    ext A
    simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_powerset, hS, ext1]
    constructor
    · rintro ⟨⟨c1, c2, c3, c4, c5⟩, c6⟩
      exact ⟨fun v hv => Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨c6 hv, Finset.disjoint_left.1 c4 hv⟩, c3 v hv⟩, c2⟩
    · rintro ⟨c1, c2⟩
      have c3 : A ⊆ H := fun v hv => (Finset.mem_sdiff.1 (Finset.mem_filter.1 (c1 hv)).1).1
      exact ⟨⟨hcx.2 H b1 A c3, c2, fun v hv => (Finset.mem_filter.1 (c1 hv)).2,
        Finset.disjoint_left.2 fun v hv => (Finset.mem_sdiff.1 (Finset.mem_filter.1 (c1 hv)).1).2, hcx.2 H b1 _ (Finset.union_subset b3 c3)⟩, c3⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one] at key2
  rw [key2]
  congr 1
  refine Finset.card_bij' (fun H _ => H \ F) (fun A _ => F ∪ A) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨b0, b4⟩ := Finset.mem_filter.1 hH
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 b0
    refine Finset.mem_filter.2 ⟨hcx.2 H b1 _ Finset.sdiff_subset, inv_sdiff b2 hθ b3, fun v hv => ?_, Finset.sdiff_disjoint, by rw [Finset.union_sdiff_of_subset b3]; exact b1⟩
    have := Finset.eq_empty_iff_forall_notMem.1 b4 v
    have h5 : col v ≠ b := fun h' => this (Finset.mem_filter.2 ⟨hv, h'⟩)
    cases h6 : col v <;> cases b <;> simp_all
  · intro A hA
    obtain ⟨a1, a2, a3, a4, a5⟩ := Finset.mem_filter.1 hA
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨a5, by rw [Finset.image_union, hθ, a2], Finset.subset_union_left⟩, ?_⟩
    refine Finset.eq_empty_iff_forall_notMem.2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
    rcases Finset.mem_union.1 h3 with h | h
    · exact h4 h
    · have := a3 v h; rw [h2] at this; cases b <;> simp at this
  · intro H hH
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 (Finset.mem_filter.1 hH).1).2.2
  · intro A hA
    obtain ⟨a1, a2, a3, a4, a5⟩ := Finset.mem_filter.1 hA
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint a4

end Count
end SGX

/-! ### Part SXB -/

namespace SGX
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANPAIRS L90SPH
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem rmul (g g' : W) (v : B →₀ ℝ) : ρ (g * g') v = ρ g (ρ g' v) := by rw [map_mul]; rfl

theorem rinv (g : W) (v : B →₀ ℝ) : ρ g⁻¹ (ρ g v) = v := by rw [← rmul, inv_mul_cancel, map_one]; rfl

theorem rinv' (g : W) (v : B →₀ ℝ) : ρ g (ρ g⁻¹ v) = v := by rw [← rmul, mul_inv_cancel, map_one]; rfl

variable {a b a' b' : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) (ha' : Lists χ a') (hb' : Lists χ b')
  {G G₁ G₂ : Matrix B B ℝ}

include hM ha in
/-- a column of the window matrix depends only on the label of the column -/
theorem col_uniq (hG : IsWindow χ a a' G) (hG₁ : IsWindow χ a b' G₁) {j j' : B} (h : a' j = b' j') (hmem : a' j ∈ aPos cs) (i : B) : G i j = G₁ i j' := by
  have h1 := hG j
  have h2 := hG₁ j'
  rw [← h] at h2
  have hw : ∀ i, (levIdx χ (a' j) : ℤ) - χ.order ≤ time χ (a i) (num χ (a i) (a' j)) ∧ time χ (a i) (num χ (a i) (a' j)) ≤ (levIdx χ (a' j) : ℤ) - χ.order + χ.order + 1 := by
    intro i
    have h3 := FANFLIP.ap cs χ hM ha i
    have h4 := (F79.Base.spec cs hM χ hmem).1
    unfold time num
    split_ifs <;> constructor <;> push_cast at * <;> linarith
  have h3 : ∑ i, (G i j - G₁ i j') • lft χ (num χ (a i) (a' j)) (a i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, sub_self]
  exact sub_eq_zero.1 (FANFLIP.indep cs χ hM ha _ _ (fun i => (hw i).1) (fun i => (hw i).2) _ h3 i)

include hM ha ha' hb' in
/-- `r(C, D) x_b` depends only on `C` and `b` -/
theorem trans_col (hG : IsWindow χ a a' G) (hG₁ : IsWindow χ a b' G₁) {r r₁ : W} (hr : IsTrans χ a a' G 0 r) (hr₁ : IsTrans χ a b' G₁ 0 r₁)
    {j j' : B} (h : a' j = b' j') : ρ r (xv χ (a' j)) = ρ r₁ (xv χ (b' j')) := by
  have h1 := hr j 0 (by rw [time_zero]; exact (lev_range cs χ hM ha' j).1) (by rw [time_zero, zero_add]; exact (lev_range cs χ hM ha' j).2)
  have h2 := hr₁ j' 0 (by rw [time_zero]; exact (lev_range cs χ hM hb' j').1) (by rw [time_zero, zero_add]; exact (lev_range cs χ hM hb' j').2)
  rw [lft_zero] at h1 h2
  rw [h1, h2]
  unfold yG
  rw [h]
  congr 1
  funext i
  exact col_uniq cs χ hM ha hG hG₁ h (FANCHAR.mem_ap cs χ ha' j) i

include hM ha ha' hb in
/-- `r(C, D)⁻¹ x_a` depends only on `a` and `D` -/
theorem trans_row (hG : IsWindow χ a a' G) (hG₁ : IsWindow χ b a' G₁) {r r₁ : W} (hr : IsTrans χ a a' G 0 r) (hr₁ : IsTrans χ b a' G₁ 0 r₁)
    {i i' : B} (h : a i = b i') : ρ r⁻¹ (xv χ (a i)) = ρ r₁⁻¹ (xv χ (b i')) := by
  have h1 := ((FANTWO.unitProof_FANTWO B W M cs hM χ a a' G ha ha' hG).2.2.1 0 r hr).2.2 i 0 (by rw [time_zero]; exact (lev_range cs χ hM ha i).1)
    (by rw [time_zero, zero_add]; exact (lev_range cs χ hM ha i).2)
  have h2 := ((FANTWO.unitProof_FANTWO B W M cs hM χ b a' G₁ hb ha' hG₁).2.2.1 0 r₁ hr₁).2.2 i' 0 (by rw [time_zero]; exact (lev_range cs χ hM hb i').1)
    (by rw [time_zero, zero_add]; exact (lev_range cs χ hM hb i').2)
  rw [lft_zero] at h1 h2
  rw [h1, h2, h]

/-- the maximal face of two clusters and an element, with the transition element `r` -/
noncomputable def fac (a a' : B → B →₀ ℝ) (g r : W) : Finset (XiVtx B) :=
  Finset.univ.image (fun i => (⟨false, ⟨a i, ρ g (xv χ (a i))⟩⟩ : XiVtx B)) ∪ Finset.univ.image (fun j => (⟨true, ⟨a' j, ρ (g * r) (xv χ (a' j))⟩⟩ : XiVtx B))

theorem mem_fac {a a' : B → B →₀ ℝ} {g r : W} {v : XiVtx B} : v ∈ fac cs χ a a' g r ↔
    (∃ i, v = ⟨false, ⟨a i, ρ g (xv χ (a i))⟩⟩) ∨ ∃ j, v = ⟨true, ⟨a' j, ρ (g * r) (xv χ (a' j))⟩⟩ := by
  unfold fac
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM ha ha' hω hk in
theorem fac_mem (hG : IsWindow χ a a' G) {r : W} (hr : IsTrans χ a a' G 0 r) (g : W) : fac cs χ a a' g r ∈ Xi cs χ ω k := by
  classical
  have hp := (pairs_iff cs χ hM ha ha' hG hω hk 0 r hr g (g * r)).2 rfl
  rw [vset_zero cs χ hM ha, vset_zero cs χ hM ha'] at hp
  unfold Xi
  refine Finset.mem_biUnion.2 ⟨_, ?_, Finset.mem_powerset_self _⟩
  unfold xiFacets
  refine Finset.mem_image.2 ⟨(Finset.univ.image fun i => ⟨a i, ρ g (xv χ (a i))⟩, Finset.univ.image fun j => ⟨a' j, ρ (g * r) (xv χ (a' j))⟩), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine (facet_iff cs χ hM 0 _).2 ⟨a, g, ha, ?_⟩
    rw [vset_zero cs χ hM ha]; ext v; simp [eq_comm]
  · refine (facet_iff cs χ hM 0 _).2 ⟨a', g * r, ha', ?_⟩
    rw [vset_zero cs χ hM ha']; ext v; simp [eq_comm]
  · intro v hv v' hv'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
    exact hp _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  · unfold fac
    simp only [Finset.image_image]; rfl

theorem Xi_sub {s t : Finset (XiVtx B)} (hs : s ∈ Xi cs χ ω k) (h : t ⊆ s) : t ∈ Xi cs χ ω k := by
  unfold Xi at hs ⊢
  obtain ⟨f, hf, h1⟩ := Finset.mem_biUnion.1 hs
  exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 (h.trans (Finset.mem_powerset.1 h1))⟩

include hM hω hk in
theorem exists_fac {s : Finset (XiVtx B)} (hs : s ∈ Xi cs χ ω k) : ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (g r : W),
    Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ IsTrans χ a a' G 0 r ∧ s ⊆ fac cs χ a a' g r := by
  classical
  unfold Xi at hs
  obtain ⟨f, hf, h1⟩ := Finset.mem_biUnion.1 hs
  unfold xiFacets at hf
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 hp1
  obtain ⟨a, g, ha, hA⟩ := (facet_iff cs χ hM 0 _).1 h3
  obtain ⟨a', g', ha', hA'⟩ := (facet_iff cs χ hM 0 _).1 h4
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  obtain ⟨r, hr, -⟩ := (FANTWO.unitProof_FANTWO B W M cs hM χ a a' G ha ha' hG).1 0
  have hgr : g' = g * r := (pairs_iff cs χ hM ha ha' hG hω hk 0 r hr g g').1 fun v hv v' hv' => hp2 v (by rw [← hA] at hv; exact hv) v' (by rw [← hA'] at hv'; exact hv')
  refine ⟨a, a', G, g, r, ha, ha', hG, hr, (Finset.mem_powerset.1 h1).trans ?_⟩
  rw [vset_zero cs χ hM ha] at hA
  rw [vset_zero cs χ hM ha'] at hA'
  intro v hv
  rw [mem_fac]
  rcases Finset.mem_union.1 hv with h | h
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    have : x ∈ (p.1 : Set (CPFVtx B)) := hx
    rw [hA] at this
    obtain ⟨i, rfl⟩ := this
    exact Or.inl ⟨i, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    have : x ∈ (p.2 : Set (CPFVtx B)) := hx
    rw [hA'] at this
    obtain ⟨i, rfl⟩ := this
    exact Or.inr ⟨i, by rw [hgr]⟩

include hM hω hk in
/-- If `F ∪ A` and `F ∪ A'` are faces of the doubled complex, `A` on the first copy and `A'` on the second, then some `w ∈ W` that
fixes each vertex of `F` makes `F ∪ w A ∪ A'` a face. -/
theorem exchange {F A A' : Finset (XiVtx B)} (h1 : F ∪ A ∈ Xi cs χ ω k) (h2 : F ∪ A' ∈ Xi cs χ ω k) (hA : ∀ v ∈ A, v.half = false) (hA' : ∀ v ∈ A', v.half = true) :
    ∃ w : W, (∀ v ∈ F, xiAct cs w v = v) ∧ F ∪ A.image (xiAct cs w) ∪ A' ∈ Xi cs χ ω k := by
  obtain ⟨a, b', G₁, g, r₁, ha, hb', hG₁, hr₁, hs₁⟩ := exists_fac cs χ hM hω hk h1
  obtain ⟨b, a', G₂, g', r₂, hb, ha', hG₂, hr₂, hs₂⟩ := exists_fac cs χ hM hω hk h2
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  obtain ⟨r, hr, -⟩ := (FANTWO.unitProof_FANTWO B W M cs hM χ a a' G ha ha' hG).1 0
  set g₁ : W := g' * r₂ * r⁻¹ with hg₁
  have e2 : g₁ * r = g' * r₂ := by rw [hg₁, inv_mul_cancel_right]
  have hF : ∀ v ∈ F, v ∈ fac cs χ a a' g r ∧ v ∈ fac cs χ a a' g₁ r := by
    intro v hv
    have m1 := (mem_fac cs χ).1 (hs₁ (Finset.mem_union_left _ hv))
    have m2 := (mem_fac cs χ).1 (hs₂ (Finset.mem_union_left _ hv))
    rcases m1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases m2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · have h3 : a i = b i' := by rw [hi] at hi'; exact congrArg (fun v : XiVtx B => v.vtx.root) hi'
        have h4 := trans_row cs χ hM ha hb ha' hG hG₂ hr hr₂ h3
        refine ⟨(mem_fac cs χ).2 (Or.inl ⟨i, hi⟩), (mem_fac cs χ).2 (Or.inl ⟨i, ?_⟩)⟩
        rw [hi', hg₁, rmul, h4, rmul, rinv', h3]
      · rw [hi] at hj'; exact absurd (congrArg XiVtx.half hj') (by simp)
    · rcases m2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · rw [hj] at hi'; exact absurd (congrArg XiVtx.half hi') (by simp)
      · have h3 : a' j' = b' j := by rw [hj] at hj'; exact (congrArg (fun v : XiVtx B => v.vtx.root) hj').symm
        have h4 := trans_col cs χ hM ha ha' hb' hG hG₁ hr hr₁ h3
        refine ⟨(mem_fac cs χ).2 (Or.inr ⟨j', ?_⟩), (mem_fac cs χ).2 (Or.inr ⟨j', by rw [e2]; exact hj'⟩)⟩
        rw [hj, rmul, rmul, h4, h3]
  have hmap : ∀ v ∈ fac cs χ a a' g r, xiAct cs (g₁ * g⁻¹) v ∈ fac cs χ a a' g₁ r := by
    intro v hv
    rcases (mem_fac cs χ).1 hv with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine (mem_fac cs χ).2 (Or.inl ⟨i, ?_⟩)
      unfold xiAct act; dsimp only; rw [← rmul, inv_mul_cancel_right]
    · refine (mem_fac cs χ).2 (Or.inr ⟨j, ?_⟩)
      unfold xiAct act; dsimp only; rw [← rmul, ← mul_assoc, inv_mul_cancel_right]
  have hlab : ∀ v ∈ fac cs χ a a' g₁ r, ∀ v' ∈ fac cs χ a a' g₁ r, v.half = v'.half → v.vtx.root = v'.vtx.root → v = v' := by
    intro v hv v' hv' h3 h4
    rcases (mem_fac cs χ).1 hv with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases (mem_fac cs χ).1 hv' with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · dsimp only at h4; rw [h4]
    · exact absurd h3 (by simp)
    · exact absurd h3 (by simp)
    · dsimp only at h4; rw [h4]
  refine ⟨g₁ * g⁻¹, fun v hv => hlab _ (hmap v (hF v hv).1) _ (hF v hv).2 rfl rfl, Xi_sub cs χ (fac_mem cs χ hM ha ha' hω hk hG hr g₁) ?_⟩
  intro v hv
  rcases Finset.mem_union.1 hv with hv | hv
  · rcases Finset.mem_union.1 hv with hv | hv
    · exact (hF v hv).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      refine hmap x ?_
      rcases (mem_fac cs χ).1 (hs₁ (Finset.mem_union_right _ hx)) with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact (mem_fac cs χ).2 (Or.inl ⟨i, hi⟩)
      · have := hA x hx; rw [hj] at this; exact absurd this (by simp)
  · rcases (mem_fac cs χ).1 (hs₂ (Finset.mem_union_right _ hv)) with ⟨i, hi⟩ | ⟨j, hj⟩
    · have := hA' v hv; rw [hi] at this; exact absurd this (by simp)
    · exact (mem_fac cs χ).2 (Or.inr ⟨j, by rw [e2]; exact hj⟩)

end
end SGX

/-! ### Part SXC -/

namespace SGX
open F1 F16 F74 L90SPH

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section Fan
variable {ι : Type} [LinearOrder ι] {U : Type} [AddCommGroup U] [Module ℝ U] {r : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ r Φ)

/-- the relative interior of the cone of `c` -/
def ocone (r : ι → U) (c : Finset ι) : Set U := {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 < l a) ∧ x = ∑ a ∈ c, l a • r a}

theorem ocone_sub {c : Finset ι} {x : U} (h : x ∈ ocone r c) : x ∈ coneOf r c := by
  obtain ⟨l, h1, h2⟩ := h; exact ⟨l, fun a ha => (h1 a ha).le, h2⟩

include hF in
theorem fan_cx : IsComplex Φ := hF.1

include hF in
theorem ex_carrier (x : U) : ∃ c ∈ Φ, x ∈ ocone r c := by
  obtain ⟨c, hc, l, h1, h2⟩ := hF.2.2.2.2 x trivial
  refine ⟨c.filter fun a => l a ≠ 0, hF.1.2 c hc _ (Finset.filter_subset _ _), l, fun a ha => ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha
    exact lt_of_le_of_ne (h1 a h3) (Ne.symm h4)
  · rw [h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not.1 h, zero_smul]

include hF in
theorem carrier_sub {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {x : U} (h : x ∈ ocone r c) (h' : x ∈ coneOf r c') : c ⊆ c' := by
  have h1 : x ∈ coneOf r (c ∩ c') := by rw [← hF.2.2.2.1 c hc c' hc']; exact ⟨ocone_sub h, h'⟩
  obtain ⟨l, h2, h3⟩ := h
  obtain ⟨m, h4, h5⟩ := h1
  intro a ha
  by_contra hac
  have h6 : ∑ a ∈ c, l a • r a = ∑ a ∈ c, (if a ∈ c ∩ c' then m a else 0) • r a := by
    rw [← h3, h5]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
  have h7 := ROTCM.eq_of (hF.2.2.1 c hc) h6 ha
  rw [if_neg (fun h => hac (Finset.mem_inter.1 h).2)] at h7
  exact absurd (h2 a ha) (by rw [h7]; exact lt_irrefl _)

include hF in
theorem carrier_uniq {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {x : U} (h : x ∈ ocone r c) (h' : x ∈ ocone r c') : c = c' :=
  Finset.Subset.antisymm (carrier_sub hF hc hc' h (ocone_sub h')) (carrier_sub hF hc' hc h' (ocone_sub h))

variable {θ : ι → ι} {L : U →ₗ[ℝ] U} (hρ : ∀ c ∈ Φ, ∀ a ∈ c, r (θ a) = L (r a)) (hΦ : ∀ c ∈ Φ, c.image θ ∈ Φ)

include hF hρ hΦ in
/-- the smallest face of a fixed vector is invariant -/
theorem carrier_inv {c : Finset ι} (hc : c ∈ Φ) {x : U} (h : x ∈ ocone r c) (hx : L x = x) : c.image θ = c := by
  have h1 : x ∈ coneOf r (c.image θ) := by
    obtain ⟨l, h2, h3⟩ := h
    refine ⟨fun b => ∑ a ∈ c.filter fun a => θ a = b, l a, fun b _ => Finset.sum_nonneg fun a ha => (h2 a (Finset.mem_filter.1 ha).1).le, ?_⟩
    rw [← hx, h3, map_sum, ← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem θ ha)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 ha
    rw [map_smul, ← hρ c hc a h4, h5]
  exact (Finset.eq_of_subset_of_card_le (carrier_sub hF hc (hΦ c hc) h h1) Finset.card_image_le).symm

include hF in
/-- the parameters of the points of a line in a cone form a closed set -/
theorem closed_cone {c : Finset ι} (hc : c ∈ Φ) (A E : U) : IsClosed {s : ℝ | A + s • E ∈ coneOf r c} := by
  let b := Module.Basis.sumExtend (hF.2.2.1 c hc)
  have hb : ∀ a : c, b (Sum.inl a) = r a := fun a => by
    simp only [b, Module.Basis.sumExtend, Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm, Module.Basis.coe_extend]
    rfl
  have key : ∀ x : U, x ∈ coneOf r c ↔ (∀ a : c, 0 ≤ b.repr x (Sum.inl a)) ∧ ∀ j, b.repr x (Sum.inr j) = 0 := by
    intro x
    constructor
    · rintro ⟨l, h1, rfl⟩
      have h2 : ∑ a ∈ c, l a • r a = ∑ a : c, l a • b (Sum.inl a) := by
        rw [← Finset.sum_coe_sort]; exact Finset.sum_congr rfl fun a _ => by rw [hb]
      rw [h2, map_sum]
      constructor
      · intro a
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a]
        · simp [h1 a.1 a.2]
        · intro a' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun a _ => by simp
    · rintro ⟨h1, h2⟩
      refine ⟨fun a => if h : a ∈ c then b.repr x (Sum.inl ⟨a, h⟩) else 0, fun a ha => by simp only [dif_pos ha]; exact h1 _, ?_⟩
      apply b.repr.injective
      ext j
      rw [← Finset.sum_coe_sort, map_sum, Finsupp.finsetSum_apply]
      rcases j with a | j
      · rw [Finset.sum_eq_single a]
        · rw [← hb]; simp
        · intro a' _ hne; rw [← hb]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [h2, Finset.sum_eq_zero fun a _ => by rw [← hb]; simp]
  have e : {s : ℝ | A + s • E ∈ coneOf r c} = (⋂ a : c, {s : ℝ | 0 ≤ b.repr A (Sum.inl a) + s * b.repr E (Sum.inl a)}) ∩
      ⋂ j, {s : ℝ | b.repr A (Sum.inr j) + s * b.repr E (Sum.inr j) = 0} := by
    ext s
    simp only [Set.mem_setOf_eq, key, Set.mem_inter_iff, Set.mem_iInter, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_le continuous_const (by fun_prop)) (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)

include hF in
/-- the smallest face of a point of a line is contained in the smallest faces of the near points -/
theorem carrier_near {c : Finset ι} (hc : c ∈ Φ) (A E : U) {s₀ : ℝ} (h : A + s₀ • E ∈ ocone r c) :
    ∀ᶠ s in nhds s₀, ∀ c' ∈ Φ, A + s • E ∈ coneOf r c' → c ⊆ c' := by
  have h1 : ∀ c' ∈ Φ, ∀ᶠ s in nhds s₀, A + s • E ∈ coneOf r c' → c ⊆ c' := by
    intro c' hc'
    by_cases h2 : A + s₀ • E ∈ coneOf r c'
    · exact Filter.Eventually.of_forall fun s _ => carrier_sub hF hc hc' h h2
    · have h3 := (closed_cone hF hc' A E).isOpen_compl.mem_nhds (show s₀ ∈ {s : ℝ | A + s • E ∈ coneOf r c'}ᶜ from h2)
      filter_upwards [h3] with s hs h4
      exact absurd h4 hs
  exact (Filter.eventually_all_finset Φ).2 h1

end Fan

section Xi
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "ΞΞ" => Xi cs χ ω k

theorem act_inv (w : W) (v : XiVtx B) : xiAct cs w⁻¹ (xiAct cs w v) = v := by
  unfold xiAct act; dsimp only; rw [rinv]

theorem act_ray (w : W) (v : XiVtx B) : xiRay χ k (xiAct cs w v) = (ρ w (xiRay χ k v).1, ρ w (xiRay χ k v).2) := by
  unfold xiRay xiAngle xiAct act; dsimp only; rw [map_smul, map_smul]

include hM hω hk in
/-- step (1): the vertices of one copy that are added do not change the sets of the other copy -/
theorem ext_step {F F₁ : Finset (XiVtx B)} (h : F ⊆ F₁) (h₁ : F₁ ∈ ΞΞ) (hst : ∀ w : W, (∀ v ∈ F, xiAct cs w v = v) → ∀ v ∈ F₁, xiAct cs w v = v)
    (b : Bool) (hcol : ∀ v ∈ F₁, v ∉ F → v.half = !b) (θ : XiVtx B → XiVtx B) : ext1 ΞΞ θ XiVtx.half b F = ext1 ΞΞ θ XiVtx.half b F₁ := by
  have hF₁ : F ∪ F₁ \ F = F₁ := Finset.union_sdiff_of_subset h
  have h2 : ∀ v ∈ F₁ \ F, v.half = !b := fun v hv => hcol v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  ext A
  simp only [ext1, Finset.mem_filter]
  refine and_congr_right fun hA => and_congr_right fun _ => and_congr_right fun hAb => ?_
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨Finset.disjoint_left.2 fun v hv hv' => ?_, ?_⟩
    · by_cases h5 : v ∈ F
      · exact Finset.disjoint_left.1 h3 hv h5
      · have := hcol v hv' h5; rw [hAb v hv] at this; cases b <;> simp at this
    · cases b with
      | false =>
        obtain ⟨w, hw, hw'⟩ := exchange cs χ hM hω hk (F := F) (A := A) (A' := F₁ \ F) h4 (by rw [hF₁]; exact h₁) hAb h2
        have h5 := Xi_act cs χ ω k w⁻¹ hw'
        have h6 : ∀ v ∈ F₁, xiAct cs w⁻¹ v = v := fun v hv => by
          conv_lhs => rw [← hst w hw v hv]
          exact act_inv cs w v
        refine Xi_sub cs χ h5 fun v hv => ?_
        rcases Finset.mem_union.1 hv with hv | hv
        · rw [← h6 v hv]
          refine Finset.mem_image_of_mem _ ?_
          by_cases h7 : v ∈ F
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h7)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, h7⟩)
        · rw [← act_inv cs w v]
          exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
      | true =>
        obtain ⟨w, hw, hw'⟩ := exchange cs χ hM hω hk (F := F) (A := F₁ \ F) (A' := A) (by rw [hF₁]; exact h₁) h4 h2 hAb
        refine Xi_sub cs χ hw' fun v hv => ?_
        rcases Finset.mem_union.1 hv with hv | hv
        · by_cases h7 : v ∈ F
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h7)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨hv, h7⟩, hst w hw v hv⟩))
        · exact Finset.mem_union_right _ hv
  · rintro ⟨h3, h4⟩
    exact ⟨Finset.disjoint_of_subset_right h h3, Xi_sub cs χ h4 (Finset.union_subset_union_left h)⟩

include hM hω hk in
/-- step (2): the parity is the same at two invariant faces with the same stabiliser -/
theorem ext_const (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {θ : XiVtx B → XiVtx B} (hθh : ∀ v, (θ v).half = v.half)
    (hodd : ∀ G ∈ ΞΞ, G.image θ = G → ((Finset.filter (fun H => H.image θ = H ∧ G ⊆ H) ΞΞ).card : ZMod 2) = 1)
    {F F₁ : Finset (XiVtx B)} (h : F ⊆ F₁) (h₁ : F₁ ∈ ΞΞ) (hst : ∀ w : W, (∀ v ∈ F, xiAct cs w v = v) → ∀ v ∈ F₁, xiAct cs w v = v)
    (hi : F.image θ = F) (hi₁ : F₁.image θ = F₁) (b : Bool) : ((ext1 ΞΞ θ XiVtx.half b F).card : ZMod 2) = ((ext1 ΞΞ θ XiVtx.half b F₁).card : ZMod 2) := by
  set F' := F ∪ F₁.filter (fun v => v.half = !b) with hF'
  have h2 : F' ⊆ F₁ := Finset.union_subset h (Finset.filter_subset _ _)
  have h3 : F' ∈ ΞΞ := Xi_sub cs χ h₁ h2
  have h4 : F'.image θ = F' := by rw [hF', Finset.image_union, hi, inv_col hθh hi₁]
  have p := fun {G} (hG : G ∈ ΞΞ) (hG' : G.image θ = G) => ext_parity (fan_cx hF) hθh hodd hG hG' b
  have e1 := ext_step cs χ hM hω hk (Finset.subset_union_left : F ⊆ F') h3 (fun w hw v hv => hst w hw v (h2 hv)) b (fun v hv hv' => by
    rcases Finset.mem_union.1 hv with h5 | h5
    · exact absurd h5 hv'
    · exact (Finset.mem_filter.1 h5).2) θ
  have e2 := ext_step cs χ hM hω hk h2 h₁ (fun w hw v hv => hst w (fun v hv => hw v (Finset.mem_union_left _ hv)) v hv) (!b) (fun v hv hv' => by
    rw [Bool.not_not]
    by_contra h5
    exact hv' (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, by cases h6 : v.half <;> cases b <;> simp_all⟩))) θ
  rw [e1, p h3 h4, e2, ← p h₁ hi₁]

include hM hω hk in
/-- the elements of `W` that fix a vector fix each vertex of its smallest face -/
theorem stab_carrier (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {c : Finset (XiVtx B)} (hc : c ∈ ΞΞ) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ ocone (xiRay χ k) c) (w : W) :
    (∀ v ∈ c, xiAct cs w v = v) ↔ ρ w z.1 = z.1 ∧ ρ w z.2 = z.2 := by
  constructor
  · intro h
    obtain ⟨l, h1, rfl⟩ := hz
    have h2 : LinearMap.prodMap (ρ w) (ρ w) (∑ a ∈ c, l a • xiRay χ k a) = ∑ a ∈ c, l a • xiRay χ k a := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_smul]
      congr 1
      conv_rhs => rw [← h a ha, act_ray]
      rfl
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · intro h v hv
    have h1 : c.image (xiAct cs w) = c := carrier_inv (r := xiRay χ k) (Φ := Xi cs χ ω k) (θ := xiAct cs w) (L := LinearMap.prodMap (ρ w) (ρ w)) hF (fun c _ a _ => act_ray cs χ w a) (fun c hc => Xi_act cs χ ω k w hc) hc hz (Prod.ext h.1 h.2)
    have h2 : xiAct cs w v ∈ c := h1 ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨a, a', G, g, r, -, -, -, -, hs⟩ := exists_fac cs χ hM hω hk hc
    rcases (mem_fac cs χ).1 (hs hv) with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases (mem_fac cs χ).1 (hs h2) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have : a j = a i := by rw [hi] at hj; exact (congrArg (fun v : XiVtx B => v.vtx.root) hj).symm
      rw [hj, hi, this]
    · rw [hi] at hj; exact absurd (congrArg XiVtx.half hj) (by simp [xiAct])
    · rw [hi] at hj; exact absurd (congrArg XiVtx.half hj) (by simp [xiAct])
    · have : a' j = a' i := by rw [hi] at hj; exact (congrArg (fun v : XiVtx B => v.vtx.root) hj).symm
      rw [hj, hi, this]

/-- a real number `t` such that only the common stabiliser of `p₁`, `p₂` fixes `p₁ + t p₂` -/
theorem ex_t (p₁ p₂ : B →₀ ℝ) : ∃ t : ℝ, ∀ w : W, ρ w (p₁ + t • p₂) = p₁ + t • p₂ → ρ w p₁ = p₁ ∧ ρ w p₂ = p₂ := by
  have h1 : ∀ w : W, ({t : ℝ | ρ w (p₁ + t • p₂) = p₁ + t • p₂ ∧ ¬ (ρ w p₁ = p₁ ∧ ρ w p₂ = p₂)}).Finite := by
    intro w
    refine Set.Subsingleton.finite fun t ht t' ht' => ?_
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨h3, -⟩ := ht'
    by_contra hne
    rw [map_add, map_smul] at h1 h3
    have h4 : (t - t') • (ρ w p₂ - p₂) = 0 := by
      have : (t - t') • (ρ w p₂ - p₂) = (ρ w p₁ + t • ρ w p₂ - (p₁ + t • p₂)) - (ρ w p₁ + t' • ρ w p₂ - (p₁ + t' • p₂)) := by
        rw [sub_smul, smul_sub, smul_sub]; abel
      rw [this, h1, h3, sub_self, sub_self, sub_self]
    have h5 : ρ w p₂ = p₂ := sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne))
    exact h2 ⟨by rw [h5] at h1; exact add_right_cancel h1, h5⟩
  obtain ⟨t, ht⟩ := (Set.finite_iUnion h1).infinite_compl.nonempty
  refine ⟨t, fun w hw => ?_⟩
  by_contra h
  exact ht (Set.mem_iUnion.2 ⟨w, hw, h⟩)

include hM hω hk in
/-- step (3): the parity at the smallest face of `(p₁, p₂)` is that at the smallest face of the real point `p₁ + t p₂` -/
theorem ext_path (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {θ : XiVtx B → XiVtx B} (hθh : ∀ v, (θ v).half = v.half)
    (hodd : ∀ G ∈ ΞΞ, G.image θ = G → ((Finset.filter (fun H => H.image θ = H ∧ G ⊆ H) ΞΞ).card : ZMod 2) = 1)
    {q : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hρ : ∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay χ k (θ a) = LinearMap.prodMap q q (xiRay χ k a)) (hΞΞ : ∀ c ∈ ΞΞ, c.image θ ∈ ΞΞ)
    {p₁ p₂ : B →₀ ℝ} (h₁ : q p₁ = p₁) (h₂ : q p₂ = p₂) {b : Finset (XiVtx B)} (hb : b ∈ ΞΞ) (hbz : (p₁, p₂) ∈ ocone (xiRay χ k) b)
    {t : ℝ} (ht : ∀ w : W, ρ w (p₁ + t • p₂) = p₁ + t • p₂ → ρ w p₁ = p₁ ∧ ρ w p₂ = p₂) {b₀ : Finset (XiVtx B)} (hb₀ : b₀ ∈ ΞΞ) (hbz₀ : (p₁ + t • p₂, 0) ∈ ocone (xiRay χ k) b₀)
    (e : Bool) : ((ext1 ΞΞ θ XiVtx.half e b).card : ZMod 2) = ((ext1 ΞΞ θ XiVtx.half e b₀).card : ZMod 2) := by
  set A : (B →₀ ℝ) × (B →₀ ℝ) := (p₁, p₂) with hA
  set E : (B →₀ ℝ) × (B →₀ ℝ) := (t • p₂, -p₂) with hE
  have hu : ∀ s : ℝ, A + s • E = (p₁ + (s * t) • p₂, (1 - s) • p₂) := by
    intro s
    refine Prod.ext ?_ ?_
    · simp [hA, hE, smul_smul]
    · simp only [hA, hE, Prod.snd_add, Prod.smul_snd, smul_neg, sub_smul, one_smul]; abel
  have hstab : ∀ s : ℝ, ∀ w : W, (ρ w (A + s • E).1 = (A + s • E).1 ∧ ρ w (A + s • E).2 = (A + s • E).2) ↔ ρ w p₁ = p₁ ∧ ρ w p₂ = p₂ := by
    intro s w
    rw [hu]
    dsimp only
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hs : s = 1
      · subst hs; rw [one_mul] at h3; exact ht w h3
      · rw [map_smul] at h4
        have h5 := smul_right_injective _ (sub_ne_zero.2 (Ne.symm hs)) h4
        rw [map_add, map_smul, h5] at h3
        exact ⟨add_right_cancel h3, h5⟩
    · rintro ⟨h3, h4⟩
      rw [map_add, map_smul, map_smul, h3, h4]; exact ⟨rfl, rfl⟩
  have hfix : ∀ s : ℝ, LinearMap.prodMap q q (A + s • E) = A + s • E := by
    intro s; rw [hu]; simp only [LinearMap.prodMap_apply, map_add, map_smul, h₁, h₂]
  have hci : ∀ c ∈ ΞΞ, ∀ x ∈ ocone (xiRay χ k) c, LinearMap.prodMap q q x = x → c.image θ = c := fun c hc x h hx =>
    carrier_inv (r := xiRay χ k) (Φ := Xi cs χ ω k) (θ := θ) (L := LinearMap.prodMap q q) hF hρ hΞΞ hc h hx
  choose C hC hC' using fun s : ℝ => ex_carrier hF (A + s • E)
  set f : ℝ → ZMod 2 := fun s => ((ext1 ΞΞ θ XiVtx.half e (C s)).card : ZMod 2) with hf
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s₀
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [carrier_near hF (hC s₀) A E (hC' s₀)] with s hs
    have h3 := hs (C s) (hC s) (ocone_sub (hC' s))
    exact (ext_const cs χ hM hω hk hF hθh hodd h3 (hC s) (fun w hw => (stab_carrier cs χ hM hω hk hF (hC s) (hC' s) w).2 ((hstab s w).2 ((hstab s₀ w).1
      ((stab_carrier cs χ hM hω hk hF (hC s₀) (hC' s₀) w).1 hw)))) (hci _ (hC s₀) _ (hC' s₀) (hfix s₀)) (hci _ (hC s) _ (hC' s) (hfix s)) e).symm
  have h01 : f 0 = f 1 := isPreconnected_univ.constant hcont.continuousOn trivial trivial
  have e0 : C 0 = b := carrier_uniq hF (hC 0) hb (hC' 0) (by rw [zero_smul, add_zero]; exact hbz)
  have e1 : C 1 = b₀ := carrier_uniq hF (hC 1) hb₀ (hC' 1) (by rw [hu, one_mul, sub_self, zero_smul]; exact hbz₀)
  rw [hf] at h01
  dsimp only at h01
  rwa [e0, e1] at h01

end Xi
end SGX

/-! ### Part SXD -/

namespace SGX
open F1 F16 F74 F76 L90SPH FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section Real
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M
local notation "ΞΞ" => Xi cs χ ω k

theorem bf_inv (w : W) (u v : B →₀ ℝ) : bf u (ρ w v) = bf (ρ w⁻¹ u) v := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs w (ρ w⁻¹ u) v, rinv']

include hM hω hk in
theorem base_ray (g : W) (i : B) : ∃ t : ℝ, 0 < t ∧ xiRay χ k (baseVtx cs χ g i) = t • ((ρ g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) :=
  (F80.Opt96.hx96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ) g).1 i

include hM hω hk in
theorem base_face (g : W) (J : Finset B) : J.image (baseVtx cs χ g) ∈ ΞΞ := by
  have hS : XiStar cs χ ω k := F78.StarGlue.xiStar_glue cs hM χ ω hω k hk
  have h1 := (hS g _).2 ⟨fun _ => true, rfl⟩
  rw [← F76.XiBase.facets_xi cs χ ω k] at h1
  exact Xi_sub cs χ (Finset.mem_filter.1 h1.1).1 ((Finset.image_subset_image (Finset.subset_univ J)).trans (starBase_eq cs χ g ▸ h1.2))

include hM hω hk in
theorem base_ocone (g : W) (J : Finset B) (a : B → ℝ) (ha : ∀ i ∈ J, 0 < a i) :
    ((∑ i ∈ J, a i • ρ g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ ocone (xiRay χ k) (J.image (baseVtx cs χ g)) := by
  choose t ht hbr using base_ray cs χ hM hω hk g
  refine ⟨Function.extend (baseVtx cs χ g) (fun i => a i / t i) 0, fun v hv => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [(base_inj cs χ _).extend_apply]; exact div_pos (ha i hi) (ht i)
  · rw [Finset.sum_image (base_inj cs χ _).injOn]
    have : ∀ i ∈ J, Function.extend (baseVtx cs χ g) (fun i => a i / t i) 0 (baseVtx cs χ g i) • xiRay χ k (baseVtx cs χ g i) = ((a i • ρ g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := fun i _ => by
      rw [(base_inj cs χ _).extend_apply, hbr, smul_smul, div_mul_cancel₀ _ (ht i).ne', Prod.smul_mk, smul_zero]
    rw [Finset.sum_congr rfl this]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; simp

theorem dom (y : B →₀ ℝ) : ∃ g : W, ∀ i, 0 ≤ bf (simpleRoot i) (ρ g⁻¹ y) := by
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs y
  exact ⟨w⁻¹, fun i => by rw [inv_inv]; exact hw i⟩

include hM hω hk in
/-- the smallest face of a real vector -/
theorem real_carrier (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {y : B →₀ ℝ} {G : Finset (XiVtx B)} (hG : G ∈ ΞΞ) (hy : (y, 0) ∈ ocone (xiRay χ k) G) {g : W}
    (hd : ∀ i, 0 ≤ bf (simpleRoot i) (ρ g⁻¹ y)) : G = (Finset.univ.filter fun i => 0 < bf (simpleRoot i) (ρ g⁻¹ y)).image (baseVtx cs χ g) := by
  refine carrier_uniq hF hG (base_face cs χ hM hω hk g _) hy ?_
  have h1 : y = ∑ i ∈ Finset.univ.filter (fun i => 0 < bf (simpleRoot i) (ρ g⁻¹ y)), bf (simpleRoot i) (ρ g⁻¹ y) • ρ g (ω i) := by
    have := congrArg (ρ g) (expand cs hω (ρ g⁻¹ y))
    rw [rinv', map_sum] at this
    conv_lhs => rw [this]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [map_smul]
    · rw [le_antisymm (not_lt.1 h) (hd i), zero_smul, map_zero]
  have h2 := base_ocone cs χ hM hω hk g (Finset.univ.filter fun i => 0 < bf (simpleRoot i) (ρ g⁻¹ y)) (fun i => bf (simpleRoot i) (ρ g⁻¹ y)) (fun i hi => (Finset.mem_filter.1 hi).2)
  rwa [← h1] at h2

include hM hω hk in
theorem base_pt (g : W) (i : B) : ∃ r : ℝ, r ≠ 0 ∧ (baseVtx cs χ g i).vtx.pt = r • ρ g (ω i) := by
  obtain ⟨t, ht, h⟩ := base_ray cs χ hM hω hk g i
  have h1 : Real.cos (xiAngle χ k (baseVtx cs χ g i)) • (baseVtx cs χ g i).vtx.pt = t • ρ g (ω i) := congrArg Prod.fst h
  have hω0 : ρ g (ω i) ≠ 0 := fun h0 => by
    have h2 := congrArg (ρ g⁻¹) h0
    rw [rinv, map_zero] at h2
    have h3 : bf (simpleRoot i) (ω i) = 1 := by have := hω i i; simpa using this
    rw [h2, map_zero] at h3; exact zero_ne_one h3
  have hc : Real.cos (xiAngle χ k (baseVtx cs χ g i)) ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at h1
    exact (smul_ne_zero ht.ne' hω0) h1.symm
  exact ⟨_, div_ne_zero ht.ne' hc, by rw [div_eq_inv_mul, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

include hM hω hk in
/-- a real face that contains a face `b₀` with the same stabiliser is `b₀` -/
theorem eq_of_stab (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {y : B →₀ ℝ} {G b₀ : Finset (XiVtx B)} (hG : G ∈ ΞΞ) (hy : (y, 0) ∈ ocone (xiRay χ k) G)
    (hsub : b₀ ⊆ G) (hst : ∀ w : W, (∀ v ∈ b₀, xiAct cs w v = v) → ∀ v ∈ G, xiAct cs w v = v) : b₀ = G := by
  refine Finset.Subset.antisymm hsub fun v hv => ?_
  by_contra hvb
  obtain ⟨g, hg⟩ := dom cs y
  have hGe := real_carrier cs χ hM hω hk hF hG hy hg
  have hv' := hv
  rw [hGe] at hv'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv'
  have hωij : ∀ i j, bf (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have hact : ∀ j, ρ (g * cs.simple i * g⁻¹) (ρ g (ω j)) = ρ g (ω j - (2 * bf (simpleRoot i) (ω j)) • simpleRoot i) := fun j => by
    rw [← rmul, inv_mul_cancel_right, rmul, F16.Glue.geometricRepresentation_simple_apply]
  have h1 := hst (g * cs.simple i * g⁻¹) (fun u hu => by
    have hu' := hsub hu
    rw [hGe] at hu'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hu'
    have hij : i ≠ j := fun h => hvb (by rw [← hi, h, hj]; exact hu)
    obtain ⟨r, -, hr⟩ := base_pt cs χ hM hω hk g j
    rw [← hj]
    unfold xiAct act
    rw [hr, map_smul, hact, hωij, if_neg hij, mul_zero, zero_smul, sub_zero, ← hr]) v hv
  obtain ⟨r, hr0, hr⟩ := base_pt cs χ hM hω hk g i
  rw [← hi] at h1
  have h2 : ρ (g * cs.simple i * g⁻¹) (baseVtx cs χ g i).vtx.pt = (baseVtx cs χ g i).vtx.pt := congrArg (fun v : XiVtx B => v.vtx.pt) h1
  rw [hr, map_smul, hact, hωij, if_pos rfl] at h2
  have h3 := congrArg (ρ g⁻¹) (smul_right_injective _ hr0 h2)
  rw [rinv, rinv] at h3
  have h4 := congrArg (bf (simpleRoot i)) h3
  rw [map_sub, map_smul, hωij, if_pos rfl, F16.Glue.geometricForm_simpleRoot_self] at h4
  norm_num at h4

/-- `x` is orthogonal to the fixed space of the stabiliser of `p` -/
def Perp (p x : B →₀ ℝ) : Prop := ∀ u, (∀ w : W, ρ w p = p → ρ w u = u) → bf u x = 0

/-- the splitting of a vector by the average over the stabiliser of `p` -/
theorem split (p a : B →₀ ℝ) : ∃ aX : B →₀ ℝ, (∀ w : W, ρ w p = p → ρ w aX = aX) ∧ Perp cs p (a - aX) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  set S : Finset W := Finset.univ.filter fun w => ρ w p = p with hS
  have h1 : (1 : W) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_one]; rfl⟩
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h1)
  refine ⟨(S.card : ℝ)⁻¹ • ∑ w ∈ S, ρ w a, fun w hw => ?_, fun u hu => ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_equiv (Equiv.mulLeft w) (fun v => ?_) fun v _ => by rw [← rmul]; rfl
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
    constructor
    · intro h; rw [rmul, h, hw]
    · intro h
      rw [rmul] at h
      have := congrArg (ρ w⁻¹) h
      rw [rinv] at this
      conv_rhs at this => rw [← hw, rinv]
      exact this
  · rw [map_sub, map_smul, map_sum, Finset.sum_congr rfl fun w hw => (show bf u (ρ w a) = bf u a by
      conv_lhs => rw [← hu w (Finset.mem_filter.1 hw).2]
      exact F16.Glue.geometricForm_geometricRepresentation cs w u a), Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self]

theorem perp_fix {p x : B →₀ ℝ} (hx : Perp cs p x) (h : ∀ w : W, ρ w p = p → ρ w x = x) : x = 0 := by
  by_contra h0
  exact (F16.Glue.geometricForm_pos cs x h0).ne' (hx x h)

/-- an isometry that normalises the stabiliser keeps the two parts of a fixed vector -/
theorem split_fix {p : B →₀ ℝ} {q : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hqi : ∀ u v, bf (q u) (q v) = bf u v)
    (hqn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ v, ρ w (q v) = q (ρ w' v)) {a aX : B →₀ ℝ} (ha : q a = a)
    (h1 : ∀ w : W, ρ w p = p → ρ w aX = aX) (h2 : Perp cs p (a - aX)) : q aX = aX := by
  have h3 : ∀ w : W, ρ w p = p → ρ w (q aX) = q aX := fun w hw => by
    obtain ⟨w', h4, h5⟩ := hqn w hw
    rw [h5, h1 w' h4]
  set z := aX - q aX with hz
  have h4 : bf z (a - aX) = 0 := h2 z fun w hw => by rw [hz, map_sub, h1 w hw, h3 w hw]
  have h5 : q (a - aX) = (a - aX) + z := by rw [map_sub, ha, hz]; abel
  have h6 := hqi (a - aX) (a - aX)
  rw [h5, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h4, F16.Glue.geometricForm_comm (a - aX) z, h4] at h6
  have h7 : bf z z = 0 := by linarith
  have h8 : z = 0 := by
    by_contra h0
    exact (F16.Glue.geometricForm_pos cs z h0).ne' h7
  rw [hz] at h8
  exact (sub_eq_zero.1 h8).symm

end Real

section Cone
variable {ι : Type} [LinearOrder ι] {U : Type} [AddCommGroup U] [Module ℝ U] {r : ι → U}

theorem ocone_smul {c : Finset ι} {x : U} (h : x ∈ ocone r c) {s : ℝ} (hs : 0 < s) : s • x ∈ ocone r c := by
  obtain ⟨l, h1, rfl⟩ := h
  exact ⟨fun a => s * l a, fun a ha => mul_pos hs (h1 a ha), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _⟩

theorem ocone_add {c c' : Finset ι} (hs : c' ⊆ c) {x y : U} (h : x ∈ ocone r c) (h' : y ∈ ocone r c') : x + y ∈ ocone r c := by
  obtain ⟨l, h1, rfl⟩ := h
  obtain ⟨m, h2, rfl⟩ := h'
  refine ⟨fun a => l a + if a ∈ c' then m a else 0, fun a ha => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact add_pos (h1 a ha) (h2 a h)
    · rw [add_zero]; exact h1 a ha
  · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]

theorem inv_sum {A : Finset ι} {θ : ι → ι} {L : U →ₗ[ℝ] U} (h : ∀ a ∈ A, r (θ a) = L (r a)) (hA : A.image θ = A) : L (∑ a ∈ A, r a) = ∑ a ∈ A, r a := by
  have hinj : Set.InjOn θ A := Finset.card_image_iff.1 (by rw [hA])
  conv_rhs => rw [← hA, Finset.sum_image hinj]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a ha => (h a ha).symm

theorem ocone_union {b A : Finset ι} (hd : Disjoint A b) {x : U} (h : x ∈ ocone r b) : x + ∑ a ∈ A, r a ∈ ocone r (b ∪ A) := by
  obtain ⟨l, h1, rfl⟩ := h
  refine ⟨fun a => if a ∈ b then l a else 1, fun a _ => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h1 a h
    · exact one_pos
  · rw [Finset.sum_union hd.symm]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [if_pos ha]
    · exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [if_neg (Finset.disjoint_left.1 hd ha), one_smul]

end Cone
end SGX

/-! ### Part SXR -/
/-!
# The count at a real point: the number is odd
(The hand proof is in the module SXD.)
-/
namespace SGX
open F1 F16 F74 F76 L90SPH FANREAL Filter Topology

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section Real
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M
local notation "ΞΞ" => Xi cs χ ω k
local notation "VV" => (B →₀ ℝ) × (B →₀ ℝ)

/-- the complex conjugation `(z₁, z₂) ↦ (z₁, -z₂)` -/
noncomputable def cj (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- the zero walls of `v⁻¹ p` -/
def zw (p : B →₀ ℝ) (v : W) : Set B := {i | bf (simpleRoot i) (ρ v⁻¹ p) = 0}

include hM hω hk in
/-- for `z` fixed by the stabiliser of `p`, the smallest face of `p + s z` is `b₀` for small `s` -/
theorem near_X (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {p z : B →₀ ℝ} {b₀ : Finset (XiVtx B)} (hb₀ : b₀ ∈ ΞΞ) (hp : (p, 0) ∈ ocone (xiRay χ k) b₀)
    (hz : ∀ w : W, ρ w p = p → ρ w z = z) : ∀ᶠ s : ℝ in 𝓝 0, (p + s • z, 0) ∈ ocone (xiRay χ k) b₀ := by
  have h1 := carrier_near hF hb₀ ((p, 0) : VV) ((z, 0) : VV) (s₀ := 0) (by rw [zero_smul, add_zero]; exact hp)
  filter_upwards [h1] with s hs
  have e : ((p, 0) : VV) + s • ((z, 0) : VV) = (p + s • z, 0) := Prod.ext rfl (by simp)
  rw [e] at hs
  obtain ⟨G, hG, hG'⟩ := ex_carrier hF ((p + s • z, 0) : VV)
  have h2 := hs G hG (ocone_sub hG')
  have h3 := eq_of_stab cs χ hM hω hk hF hG hG' h2 fun w hw => by
    have h4 := ((stab_carrier cs χ hM hω hk hF hb₀ hp w).1 hw).1
    exact (stab_carrier cs χ hM hω hk hF hG hG' w).2 ⟨by dsimp only at h4 ⊢; rw [map_add, map_smul, h4, hz w h4], map_zero _⟩
  rw [h3]; exact hG'

include hM hω hk in
/-- the two extensions in the directions `x` and `-x` are both on the first copy or both not -/
theorem same_copy (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {p x : B →₀ ℝ} {b₀ G₁ G₂ : Finset (XiVtx B)} (hb₀ : b₀ ∈ ΞΞ) (hp : (p, 0) ∈ ocone (xiRay χ k) b₀) {s : ℝ} (hs : 0 < s)
    (hG₁ : G₁ ∈ ΞΞ) (h₁ : (p + s • x, 0) ∈ ocone (xiRay χ k) G₁) (hG₂ : G₂ ∈ ΞΞ) (h₂ : (p + s • -x, 0) ∈ ocone (xiRay χ k) G₂)
    (hsm : ∀ (v : W) (i : B), (0 < bf (simpleRoot i) (ρ v⁻¹ p) → 0 < bf (simpleRoot i) (ρ v⁻¹ p) + s * bf (simpleRoot i) (ρ v⁻¹ (-x))) ∧
      (bf (simpleRoot i) (ρ v⁻¹ p) < 0 → bf (simpleRoot i) (ρ v⁻¹ p) + s * bf (simpleRoot i) (ρ v⁻¹ x) < 0) ∧
      (0 < bf (simpleRoot i) (ρ v⁻¹ p) → 0 < bf (simpleRoot i) (ρ v⁻¹ p) + s * bf (simpleRoot i) (ρ v⁻¹ x)))
    (hC : ∀ v : W, (∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) → ∀ i, bf (simpleRoot i) (ρ v⁻¹ p) = 0 → bf (simpleRoot i) (ρ v⁻¹ x) ≠ 0 →
      χ.colour (opp cs (zw cs p v) i) = χ.colour i) :
    (∀ v ∈ G₁, v ∉ b₀ → v.half = false) ↔ ∀ v ∈ G₂, v ∉ b₀ → v.half = false := by
  classical
  obtain ⟨v, hv⟩ := dom cs (p + s • x)
  have ex1 : ∀ (u : W) (y : B →₀ ℝ) (i : B), bf (simpleRoot i) (ρ u⁻¹ (p + s • y)) = bf (simpleRoot i) (ρ u⁻¹ p) + s * bf (simpleRoot i) (ρ u⁻¹ y) := fun u y i => by
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
  have hpv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p) := fun i => by
    by_contra h
    have := hv i
    rw [ex1] at this
    linarith [(hsm v i).2.1 (not_le.1 h)]
  set J := zw cs p v with hJ
  have hfin := F27.Glue.finite_parabolic cs J
  have hLL : (longest cs J)⁻¹ = longest cs J := F27.Glue.longest_inv cs J
  have hLp : ρ (longest cs J) (ρ v⁻¹ p) = ρ v⁻¹ p := by
    refine (F73.Dom.common_dominant_fixer cs {ρ v⁻¹ p} (fun y hy i => by rw [Finset.mem_singleton.1 hy]; exact hpv i) (longest cs J)).2 ?_ _ (Finset.mem_singleton_self _)
    have e : {i | ∀ y ∈ ({ρ v⁻¹ p} : Finset (B →₀ ℝ)), bf (simpleRoot i) y = 0} = J := by
      ext i; simp [hJ, zw]
    rw [e]; exact F27.Glue.longest_mem_parabolic cs J
  set v' := v * longest cs J with hv'
  have hv'i : ∀ y, ρ v'⁻¹ y = ρ (longest cs J) (ρ v⁻¹ y) := fun y => by rw [hv', mul_inv_rev, hLL, rmul]
  have hp' : ∀ i, bf (simpleRoot i) (ρ v'⁻¹ p) = bf (simpleRoot i) (ρ v⁻¹ p) := fun i => by rw [hv'i, hLp]
  have hoppJ : ∀ i ∈ J, opp cs J i ∈ J := fun i hi => F27.Glue.opp_mem cs J hi
  have hx' : ∀ i ∈ J, bf (simpleRoot i) (ρ v'⁻¹ (-x)) = bf (simpleRoot (opp cs J i)) (ρ v⁻¹ x) := fun i hi => by
    rw [hv'i, bf_inv, hLL, (show ρ (longest cs J) (simpleRoot i) = -simpleRoot (opp cs J i) from (F27.Glue.longest_simpleRoot_parabolic cs J hfin hi).2), map_neg, LinearMap.neg_apply, map_neg, map_neg, neg_neg]
  have hdx : ∀ i ∈ J, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ x) := fun i hi => by
    have h3 := hv i
    rw [ex1, show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hi, zero_add] at h3
    exact nonneg_of_mul_nonneg_right h3 hs
  have hd' : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v'⁻¹ (p + s • -x)) := fun i => by
    rw [ex1]
    by_cases hi : i ∈ J
    · rw [hp', show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hi, zero_add, hx' i hi]
      exact mul_nonneg hs.le (hdx _ (hoppJ i hi))
    · have h3 : 0 < bf (simpleRoot i) (ρ v'⁻¹ p) := by
        rw [hp']; exact lt_of_le_of_ne (hpv i) (Ne.symm hi)
      exact ((hsm v' i).1 h3).le
  have e₁ := real_carrier cs χ hM hω hk hF hG₁ h₁ hv
  have e₂ := real_carrier cs χ hM hω hk hF hG₂ h₂ hd'
  have b₁ := real_carrier cs χ hM hω hk hF hb₀ hp hpv
  have b₂ := real_carrier cs χ hM hω hk hF hb₀ hp (g := v') (fun i => by rw [hp']; exact hpv i)
  have m₁ : (∀ u ∈ G₁, u ∉ b₀ → u.half = false) ↔ ∀ i ∈ J, 0 < bf (simpleRoot i) (ρ v⁻¹ x) → χ.colour i = false := by
    constructor
    · intro h i hi hpos
      refine h (baseVtx cs χ v i) ?_ ?_
      · rw [e₁]
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        rw [ex1, show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hi, zero_add]; exact mul_pos hs hpos
      · rw [b₁]
        intro h'
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h'
        rw [base_inj cs χ v hji] at hj
        have := (Finset.mem_filter.1 hj).2
        rw [show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hi] at this; exact lt_irrefl _ this
    · intro h u hu hub
      rw [e₁] at hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      have h3 := (Finset.mem_filter.1 hi).2
      have hiJ : i ∈ J := by
        by_contra hiJ
        refine hub ?_
        rw [b₁]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne (hpv i) (Ne.symm hiJ)⟩)
      rw [ex1, show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hiJ, zero_add] at h3
      exact h i hiJ (pos_of_mul_pos_right h3 hs.le)
  have m₂ : (∀ u ∈ G₂, u ∉ b₀ → u.half = false) ↔ ∀ i ∈ J, 0 < bf (simpleRoot (opp cs J i)) (ρ v⁻¹ x) → χ.colour i = false := by
    constructor
    · intro h i hi hpos
      refine h (baseVtx cs χ v' i) ?_ ?_
      · rw [e₂]
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        rw [ex1, hp', show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hi, zero_add, hx' i hi]; exact mul_pos hs hpos
      · rw [b₂]
        intro h'
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h'
        rw [base_inj cs χ v' hji] at hj
        have := (Finset.mem_filter.1 hj).2
        rw [hp', show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hi] at this; exact lt_irrefl _ this
    · intro h u hu hub
      rw [e₂] at hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      have h3 := (Finset.mem_filter.1 hi).2
      have hiJ : i ∈ J := by
        by_contra hiJ
        refine hub ?_
        rw [b₂]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hp']; exact lt_of_le_of_ne (hpv i) (Ne.symm hiJ)⟩)
      rw [ex1, hp', show bf (simpleRoot i) (ρ v⁻¹ p) = 0 from hiJ, zero_add, hx' i hiJ] at h3
      exact h i hiJ (pos_of_mul_pos_right h3 hs.le)
  rw [m₁, m₂]
  have hoo : ∀ i ∈ J, opp cs J (opp cs J i) = i := fun i hi => F27.Glue.opp_opp cs J hi
  constructor
  · intro h i hi hpos
    have h3 := h _ (hoppJ i hi) hpos
    have h4 := hC v hpv _ (hoppJ i hi) hpos.ne'
    rw [← hJ, hoo i hi, h3] at h4
    exact h4
  · intro h i hi hpos
    have h3 := h _ (hoppJ i hi) (by rw [hoo i hi]; exact hpos)
    have h4 := hC v hpv i hi hpos.ne'
    rw [← hJ, h3] at h4
    exact h4.symm

include hM hω hk in

theorem real_odd (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {θ κ : XiVtx B → XiVtx B} {q : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)}
    (hθρ : ∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay χ k (θ a) = LinearMap.prodMap q q (xiRay χ k a)) (hθΦ : ∀ c ∈ ΞΞ, c.image θ ∈ ΞΞ)
    (hκρ : ∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay χ k (κ a) = cj B (xiRay χ k a)) (hκΦ : ∀ c ∈ ΞΞ, c.image κ ∈ ΞΞ)
    {p : B →₀ ℝ} (hqp : q p = p) (hqi : ∀ u v, bf (q u) (q v) = bf u v)
    (hqn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ v, ρ w (q v) = q (ρ w' v))
    {b₀ : Finset (XiVtx B)} (hb₀ : b₀ ∈ ΞΞ) (hp : (p, 0) ∈ ocone (xiRay χ k) b₀)
    (hN : ∀ x x', x ≠ 0 → q x = x → Perp cs p x → q x' = x' → Perp cs p x' → ∃ c : ℝ, x' = c • x)
    (hC : ∀ v : W, (∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) → ∀ x, q x = x → Perp cs p x → ∀ i, bf (simpleRoot i) (ρ v⁻¹ p) = 0 → bf (simpleRoot i) (ρ v⁻¹ x) ≠ 0 →
      χ.colour (opp cs (zw cs p v) i) = χ.colour i) :
    (((ext1 ΞΞ θ XiVtx.half false b₀).filter fun A => A.image κ = A).card : ZMod 2) = 1 := by
  classical
  set S := (ext1 ΞΞ θ XiVtx.half false b₀).filter fun A => A.image κ = A with hS
  have hcx := fan_cx hF
  have hciθ : ∀ c ∈ ΞΞ, ∀ x ∈ ocone (xiRay χ k) c, LinearMap.prodMap q q x = x → c.image θ = c := fun c hc x h hx =>
    carrier_inv (r := xiRay χ k) (Φ := Xi cs χ ω k) (θ := θ) (L := LinearMap.prodMap q q) hF hθρ hθΦ hc h hx
  have hciκ : ∀ c ∈ ΞΞ, ∀ x ∈ ocone (xiRay χ k) c, cj B x = x → c.image κ = c := fun c hc x h hx =>
    carrier_inv (r := xiRay χ k) (Φ := Xi cs χ ω k) (θ := κ) (L := cj B) hF hκρ hκΦ hc h hx
  -- the elements of `S`
  have hSmem : ∀ {A}, A ∈ S ↔ A.image θ = A ∧ (∀ v ∈ A, v.half = false) ∧ Disjoint A b₀ ∧ b₀ ∪ A ∈ ΞΞ ∧ A.image κ = A := by
    intro A
    simp only [hS, ext1, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩; exact ⟨h2, h3, h4, h5, h6⟩
    · rintro ⟨h2, h3, h4, h5, h6⟩; exact ⟨⟨hcx.2 _ h5 _ Finset.subset_union_right, h2, h3, h4, h5⟩, h6⟩
  -- the real vector of an element of `S`
  have hvec : ∀ A ∈ S, ∃ a : B →₀ ℝ, q a = a ∧ (p + a, 0) ∈ ocone (xiRay χ k) (b₀ ∪ A) := by
    intro A hA
    obtain ⟨h1, h2, h3, h4, h5⟩ := hSmem.1 hA
    have hAΦ : A ∈ ΞΞ := hcx.2 _ h4 _ Finset.subset_union_right
    have e1 := inv_sum (r := xiRay χ k) (hθρ A hAΦ) h1
    have e2 := inv_sum (r := xiRay χ k) (hκρ A hAΦ) h5
    have e3 : (∑ v ∈ A, xiRay χ k v).2 = 0 := by
      have : -(∑ v ∈ A, xiRay χ k v).2 = (∑ v ∈ A, xiRay χ k v).2 := congrArg Prod.snd e2
      exact self_eq_neg.1 this.symm
    refine ⟨(∑ v ∈ A, xiRay χ k v).1, congrArg Prod.fst e1, ?_⟩
    have := ocone_union h3 hp
    have e4 : ((p, 0) : VV) + ∑ v ∈ A, xiRay χ k v = (p + (∑ v ∈ A, xiRay χ k v).1, 0) := Prod.ext rfl (by rw [Prod.snd_add, e3, add_zero])
    rwa [e4] at this
  have h0 : (∅ : Finset (XiVtx B)) ∈ S := hSmem.2 ⟨by simp, by simp, by simp, by simpa using hb₀, by simp⟩
  -- a face with the stabiliser of `p`
  have hstabP : ∀ {G : Finset (XiVtx B)} {y : B →₀ ℝ}, G ∈ ΞΞ → (y, 0) ∈ ocone (xiRay χ k) G → b₀ ⊆ G → (∀ w : W, ρ w p = p → ρ w y = y) → b₀ = G := by
    intro G y hG hy hsub hst
    refine eq_of_stab cs χ hM hω hk hF hG hy hsub fun w hw => ?_
    have h4 := ((stab_carrier cs χ hM hω hk hF hb₀ hp w).1 hw).1
    exact (stab_carrier cs χ hM hω hk hF hG hy w).2 ⟨hst w h4, map_zero _⟩
  have hempty : ∀ {A}, A ∈ S → b₀ = b₀ ∪ A → A = ∅ := by
    intro A hA h
    have h3 := (hSmem.1 hA).2.2.1
    refine Finset.eq_empty_of_forall_notMem fun v hv => Finset.disjoint_left.1 h3 hv ?_
    rw [h]; exact Finset.mem_union_right _ hv
  by_cases hx : ∃ x, x ≠ 0 ∧ q x = x ∧ Perp cs p x
  swap
  · have : S = {∅} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun A hA => ?_⟩
      obtain ⟨a, ha, hy⟩ := hvec A hA
      obtain ⟨aX, h1, h2⟩ := split cs p a
      have h3 := split_fix cs hqi hqn ha h1 h2
      have h4 : a - aX = 0 := by
        by_contra h
        exact hx ⟨_, h, by rw [map_sub, ha, h3], h2⟩
      have h5 := sub_eq_zero.1 h4
      refine hempty hA (hstabP (hSmem.1 hA).2.2.2.1 hy Finset.subset_union_left fun w hw => ?_)
      rw [map_add, hw, h5, h1 w hw]
    rw [this]; simp
  obtain ⟨x, hx0, hqx, hpx⟩ := hx
  -- the direction determines the element
  have huniq : ∀ {x' : B →₀ ℝ} {A G : Finset (XiVtx B)} {a aX : B →₀ ℝ} {c s : ℝ}, A ∈ S → (p + a, 0) ∈ ocone (xiRay χ k) (b₀ ∪ A) → (∀ w : W, ρ w p = p → ρ w aX = aX) →
      a - aX = c • x' → 0 < c → G ∈ ΞΞ → b₀ ⊆ G → (p + s • x', 0) ∈ ocone (xiRay χ k) G → 0 < s → b₀ ∪ A = G := by
    intro x' A G a aX c s hA hy haX hc hc0 hG hsub hG' hs
    have h1 := near_X cs χ hM hω hk hF hb₀ hp (z := -(c⁻¹ • (p + aX))) (fun w hw => by rw [map_neg, map_smul, map_add, hw, haX w hw])
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (p + t • -(c⁻¹ • (p + aX)), 0) ∈ ocone (xiRay χ k) b₀ := h1.filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < s := (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h2.and h3).and h4).exists
    have h5 : (p + t • x', 0) ∈ ocone (xiRay χ k) (b₀ ∪ A) := by
      have e : ((p + t • x', 0) : VV) = (c⁻¹ * t) • ((p + a, 0) : VV) + ((p + t • -(c⁻¹ • (p + aX)), 0) : VV) := by
        refine Prod.ext ?_ (by simp)
        have hx' : x' = c⁻¹ • (a - aX) := by rw [hc, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
        simp only [Prod.fst_add, Prod.smul_fst]
        rw [hx']
        module
      rw [e]
      exact ocone_add Finset.subset_union_left (ocone_smul hy (mul_pos (inv_pos.2 hc0) ht3)) ht1
    have h6 : (p + t • x', 0) ∈ ocone (xiRay χ k) G := by
      have e : ((p + t • x', 0) : VV) = (t / s) • ((p + s • x', 0) : VV) + (1 - t / s) • ((p, 0) : VV) := by
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_smul, div_mul_cancel₀ _ hs.ne', sub_smul, one_smul]
        abel
      rw [e]
      exact ocone_add hsub (ocone_smul hG' (div_pos ht3 hs)) (ocone_smul hp (sub_pos.2 ((div_lt_one hs).2 ht2)))
    exact carrier_uniq hF (hSmem.1 hA).2.2.2.1 hG h5 h6
  -- a small parameter
  have hnear : ∀ x' : B →₀ ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ c' ∈ ΞΞ, (p + s • x', 0) ∈ coneOf (xiRay χ k) c' → b₀ ⊆ c' := by
    intro x'
    have h1 := carrier_near hF hb₀ ((p, 0) : VV) ((x', 0) : VV) (s₀ := 0) (by rw [zero_smul, add_zero]; exact hp)
    refine (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs c' hc' h => hs c' hc' ?_
    have e : ((p, 0) : VV) + s • ((x', 0) : VV) = (p + s • x', 0) := Prod.ext rfl (by simp)
    rw [e]; exact h
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ (v : W) (i : B), (0 < bf (simpleRoot i) (ρ v⁻¹ p) → 0 < bf (simpleRoot i) (ρ v⁻¹ p) + s * bf (simpleRoot i) (ρ v⁻¹ (-x))) ∧
      (bf (simpleRoot i) (ρ v⁻¹ p) < 0 → bf (simpleRoot i) (ρ v⁻¹ p) + s * bf (simpleRoot i) (ρ v⁻¹ x) < 0) ∧
      (0 < bf (simpleRoot i) (ρ v⁻¹ p) → 0 < bf (simpleRoot i) (ρ v⁻¹ p) + s * bf (simpleRoot i) (ρ v⁻¹ x)) := by
    have hpos : ∀ α β : ℝ, ∀ᶠ s : ℝ in 𝓝 0, 0 < α → 0 < α + s * β := by
      intro α β
      by_cases h : 0 < α
      · have : Tendsto (fun s : ℝ => α + s * β) (𝓝 0) (𝓝 (α + 0 * β)) := by
          apply Continuous.tendsto; fun_prop
        rw [zero_mul, add_zero] at this
        exact (this.eventually (lt_mem_nhds h)).mono fun s hs _ => hs
      · exact Eventually.of_forall fun s h' => absurd h' h
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.2 fun v => eventually_all.2 fun i => ?_)
    refine (hpos _ _).and (((hpos (-bf (simpleRoot i) (ρ v⁻¹ p)) (-bf (simpleRoot i) (ρ v⁻¹ x))).mono fun s hs h => ?_).and (hpos _ _))
    have := hs (neg_pos.2 h)
    linarith
  obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hs⟩ := (((hnear x).and (hnear (-x))).and hsmall |>.and (eventually_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioi 0)).exists
  have hs : 0 < s := hs
  obtain ⟨G₁, hG₁, h₁⟩ := ex_carrier hF ((p + s • x, 0) : VV)
  obtain ⟨G₂, hG₂, h₂⟩ := ex_carrier hF ((p + s • -x, 0) : VV)
  have b₁ := hs1 G₁ hG₁ (ocone_sub h₁)
  have b₂ := hs2 G₂ hG₂ (ocone_sub h₂)
  have hsame := same_copy cs χ hM hω hk hF hb₀ hp hs hG₁ h₁ hG₂ h₂ hs3 (fun v hv i hi hi' => hC v hv x hqx hpx i hi hi')
  have hne₁ : b₀ ≠ G₁ := by
    intro h
    refine hx0 (perp_fix cs hpx fun w hw => ?_)
    have h3 := (stab_carrier cs χ hM hω hk hF hb₀ hp w).2 ⟨hw, map_zero _⟩
    have h4 := ((stab_carrier cs χ hM hω hk hF hG₁ h₁ w).1 (h ▸ h3)).1
    dsimp only at h4
    rw [map_add, map_smul, hw] at h4
    exact smul_right_injective _ hs.ne' (add_left_cancel h4)
  have hne₂ : b₀ ≠ G₂ := by
    intro h
    refine hx0 (perp_fix cs hpx fun w hw => ?_)
    have h3 := (stab_carrier cs χ hM hω hk hF hb₀ hp w).2 ⟨hw, map_zero _⟩
    have h4 := ((stab_carrier cs χ hM hω hk hF hG₂ h₂ w).1 (h ▸ h3)).1
    dsimp only at h4
    rw [map_add, map_smul, hw] at h4
    have h5 := smul_right_injective _ hs.ne' (add_left_cancel h4)
    rw [map_neg] at h5
    exact neg_injective h5
  have hne₁₂ : G₁ ≠ G₂ := by
    intro h
    have h3 := ocone_smul (ocone_add (Finset.Subset.refl _) h₁ (h ▸ h₂)) (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : (1 / 2 : ℝ) • (((p + s • x, 0) : VV) + ((p + s • -x, 0) : VV)) = (p, 0) := by
      refine Prod.ext ?_ (by simp)
      simp only [Prod.smul_fst, Prod.fst_add]
      module
    rw [e] at h3
    exact hne₁ (carrier_uniq hF hb₀ hG₁ hp h3)
  -- the two candidates
  have hcand : ∀ {G : Finset (XiVtx B)} {x' : B →₀ ℝ}, q x' = x' → G ∈ ΞΞ → (p + s • x', 0) ∈ ocone (xiRay χ k) G → b₀ ⊆ G → (G \ b₀ ∈ S ↔ ∀ v ∈ G, v ∉ b₀ → v.half = false) := by
    intro G x' hx' hG hG' hsub
    have hbθ := hciθ b₀ hb₀ _ hp (Prod.ext hqp (map_zero q))
    have hbκ := hciκ b₀ hb₀ _ hp (Prod.ext rfl (by simp [cj]))
    have hGθ := hciθ G hG _ hG' (Prod.ext (by change q (p + s • x') = _; rw [map_add, map_smul, hqp, hx']) (map_zero q))
    have hGκ := hciκ G hG _ hG' (Prod.ext rfl (by simp [cj]))
    rw [hSmem]
    constructor
    · rintro ⟨-, h, -⟩ v hv hvb; exact h v (Finset.mem_sdiff.2 ⟨hv, hvb⟩)
    · intro h
      exact ⟨inv_sdiff hGθ hbθ hsub, fun v hv => h v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2, Finset.sdiff_disjoint, by rw [Finset.union_sdiff_of_subset hsub]; exact hG,
        inv_sdiff hGκ hbκ hsub⟩
  have hcov : ∀ A ∈ S, A = ∅ ∨ A = G₁ \ b₀ ∨ A = G₂ \ b₀ := by
    intro A hA
    obtain ⟨a, ha, hy⟩ := hvec A hA
    obtain ⟨aX, h1, h2⟩ := split cs p a
    have h3 := split_fix cs hqi hqn ha h1 h2
    obtain ⟨c, hc⟩ := hN x (a - aX) hx0 hqx hpx (by rw [map_sub, ha, h3]) h2
    have hback : ∀ {G}, b₀ ∪ A = G → A = G \ b₀ := by
      rintro G rfl
      rw [Finset.union_sdiff_left]; exact (Finset.sdiff_eq_self_of_disjoint (hSmem.1 hA).2.2.1).symm
    rcases lt_trichotomy c 0 with h | h | h
    · exact Or.inr (Or.inr (hback (huniq (x' := -x) (c := -c) hA hy h1 (by rw [hc]; simp) (neg_pos.2 h) hG₂ b₂ h₂ hs)))
    · left
      rw [h, zero_smul] at hc
      refine hempty hA (hstabP (hSmem.1 hA).2.2.2.1 hy Finset.subset_union_left fun w hw => ?_)
      rw [map_add, hw, sub_eq_zero.1 hc, h1 w hw]
    · exact Or.inr (Or.inl (hback (huniq hA hy h1 hc h hG₁ b₁ h₁ hs)))
  have hA₁ : G₁ \ b₀ ≠ ∅ := fun h => hne₁ (Finset.Subset.antisymm b₁ (Finset.sdiff_eq_empty_iff_subset.1 h))
  have hA₂ : G₂ \ b₀ ≠ ∅ := fun h => hne₂ (Finset.Subset.antisymm b₂ (Finset.sdiff_eq_empty_iff_subset.1 h))
  have hA₁₂ : G₁ \ b₀ ≠ G₂ \ b₀ := fun h => hne₁₂ (by rw [← Finset.sdiff_union_of_subset b₁, h, Finset.sdiff_union_of_subset b₂])
  have c₁ := hcand hqx hG₁ h₁ b₁
  have c₂ := hcand (x' := -x) (by rw [map_neg, hqx]) hG₂ h₂ b₂
  by_cases hok : ∀ v ∈ G₁, v ∉ b₀ → v.half = false
  · have : S = {∅, G₁ \ b₀, G₂ \ b₀} := by
      ext A
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hcov A
      · rintro (rfl | rfl | rfl)
        · exact h0
        · exact c₁.2 hok
        · exact c₂.2 (hsame.1 hok)
    rw [this, Finset.card_insert_of_notMem (by simp [hA₁.symm, hA₂.symm]), Finset.card_insert_of_notMem (by simpa using hA₁₂), Finset.card_singleton]
    decide
  · have : S = {∅} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun A hA => ?_⟩
      rcases hcov A hA with h | h | h
      · exact h
      · exact absurd (c₁.1 (h ▸ hA)) hok
      · exact absurd (hsame.2 (c₂.1 (h ▸ hA))) hok
    rw [this]; simp

end Real
end SGX

/-! ### Part SXN -/

namespace SGX
open F1 F16 F74 F76 L90SPH

set_option linter.unusedSectionVars false

section Opp
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- invariance under the stabiliser of `p` -/
def PInv (p : B →₀ ℝ) (Z : Submodule ℝ (B →₀ ℝ)) : Prop := ∀ w : W, ρ w p = p → ∀ z ∈ Z, ρ w z ∈ Z

/-- some element of the stabiliser of `p` moves some vector -/
def PMov (p : B →₀ ℝ) (Z : Submodule ℝ (B →₀ ℝ)) : Prop := ∃ z ∈ Z, ∃ w : W, ρ w p = p ∧ ρ w z ≠ z

/-- the span of the minimal moved invariant subspaces of even dimension -/
noncomputable def Vev (p : B →₀ ℝ) : Submodule ℝ (B →₀ ℝ) :=
  sSup {Z | PInv cs p Z ∧ PMov cs p Z ∧ (∀ Z' ≤ Z, PInv cs p Z' → PMov cs p Z' → Z' = Z) ∧ Even (Module.finrank ℝ Z)}

/-- the connected component of `i` in `J` -/
def cmp (M : CoxeterMatrix B) (J : Set B) (i : B) : Set B := {j | Relation.ReflTransGen (fun a b => b ∈ J ∧ (coxeterGraph M).Adj a b) i j}

/-- the span of the component of `i` -/
noncomputable def Vc (J : Set B) (v : W) (i : B) : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ ((fun j => ρ v (simpleRoot j)) '' cmp M J i)

variable {p : B →₀ ℝ} {v : W}

theorem adj_iff (a b : B) : (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := F27.Glue.coxeterGraph_adj_iff M a b

theorem cmp_sub {J : Set B} {i j : B} (hi : i ∈ J) (h : j ∈ cmp M J i) : j ∈ J := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, h, -⟩
  · rw [h]; exact hi
  · exact h

theorem cmp_symm {J : Set B} {i j : B} (hi : i ∈ J) (h : j ∈ cmp M J i) : i ∈ cmp M J j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h1 h2 ih => exact Relation.ReflTransGen.head ⟨cmp_sub hi h1, h2.2.symm⟩ ih

theorem cmp_eq {J : Set B} {i j : B} (hi : i ∈ J) (h : j ∈ cmp M J i) : cmp M J j = cmp M J i := by
  ext l
  exact ⟨fun h' => Relation.ReflTransGen.trans h h', fun h' => Relation.ReflTransGen.trans (cmp_symm hi h) h'⟩

/-- the reflection in `v α_j` -/
theorem refl_ap (v : W) (j : B) (z : B →₀ ℝ) : ρ (v * cs.simple j * v⁻¹) z = z - (2 * bf (simpleRoot j) (ρ v⁻¹ z)) • ρ v (simpleRoot j) := by
  rw [rmul, rmul, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, rinv']

theorem stab_iff (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) (w : W) : ρ w p = p ↔ v⁻¹ * w * v ∈ parabolic cs (zw cs p v) := by
  have h := F73.Dom.common_dominant_fixer cs {ρ v⁻¹ p} (fun y hy i => by rw [Finset.mem_singleton.1 hy]; exact hv i) (v⁻¹ * w * v)
  have e : {i | ∀ y ∈ ({ρ v⁻¹ p} : Finset (B →₀ ℝ)), bf (simpleRoot i) y = 0} = zw cs p v := by
    ext i; simp [zw]
  rw [e] at h
  rw [← h]
  simp only [Finset.mem_singleton, forall_eq]
  rw [rmul, rmul, rinv']
  exact ⟨fun h => by rw [h], fun h => by have := congrArg (ρ v) h; rwa [rinv', rinv'] at this⟩

theorem refl_stab (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {j : B} (hj : j ∈ zw cs p v) : ρ (v * cs.simple j * v⁻¹) p = p := by
  rw [refl_ap, show bf (simpleRoot j) (ρ v⁻¹ p) = 0 from hj, mul_zero, zero_smul, sub_zero]

theorem inv_of_refl (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {Z : Submodule ℝ (B →₀ ℝ)} (h : ∀ j ∈ zw cs p v, ∀ z ∈ Z, ρ (v * cs.simple j * v⁻¹) z ∈ Z) : PInv cs p Z := by
  intro w hw
  have h1 := (stab_iff cs hv w).1 hw
  have key : ∀ u ∈ parabolic cs (zw cs p v), ∀ z ∈ Z, ρ (v * u * v⁻¹) z ∈ Z := by
    intro u hu
    unfold parabolic at hu
    induction hu using Subgroup.closure_induction with
    | mem u hu => obtain ⟨j, hj, rfl⟩ := hu; exact h j hj
    | one => intro z hz; rw [mul_one, mul_inv_cancel, map_one]; exact hz
    | mul a b _ _ ha hb =>
      intro z hz
      rw [show v * (a * b) * v⁻¹ = (v * a * v⁻¹) * (v * b * v⁻¹) by group, rmul]
      exact ha _ (hb z hz)
    | inv a _ ha =>
      intro z hz
      have hmap : Z.map (ρ (v * a * v⁻¹)) = Z := by
        refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 ha) ?_
        exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (fun x y hxy => by have := congrArg (ρ (v * a * v⁻¹)⁻¹) hxy; rwa [rinv, rinv] at this) Z)).symm
      rw [← hmap] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [show v * a⁻¹ * v⁻¹ = (v * a * v⁻¹)⁻¹ by group, rinv]; exact hy
  have := key _ h1
  rwa [show v * (v⁻¹ * w * v) * v⁻¹ = w by group] at this

theorem fixed_of_refl (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {z : B →₀ ℝ} (h : ∀ j ∈ zw cs p v, bf (simpleRoot j) (ρ v⁻¹ z) = 0) (w : W) (hw : ρ w p = p) : ρ w z = z := by
  have h1 := inv_of_refl cs hv (Z := Submodule.span ℝ {z}) (fun j hj y hy => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [refl_ap, map_smul, map_smul, h j hj, smul_zero, mul_zero, zero_smul, sub_zero]; exact hy)
  -- direct induction for the pointwise statement
  have h2 := (stab_iff cs hv w).1 hw
  have key : ∀ u ∈ parabolic cs (zw cs p v), ρ (v * u * v⁻¹) z = z := by
    intro u hu
    unfold parabolic at hu
    induction hu using Subgroup.closure_induction with
    | mem u hu => obtain ⟨j, hj, rfl⟩ := hu; rw [refl_ap, h j hj, mul_zero, zero_smul, sub_zero]
    | one => rw [mul_one, mul_inv_cancel, map_one]; rfl
    | mul a b _ _ ha hb => rw [show v * (a * b) * v⁻¹ = (v * a * v⁻¹) * (v * b * v⁻¹) by group, rmul, hb, ha]
    | inv a _ ha =>
      rw [show v * a⁻¹ * v⁻¹ = (v * a * v⁻¹)⁻¹ by group]
      conv_lhs => rw [← ha]
      exact rinv cs _ _
  have := key _ h2
  rwa [show v * (v⁻¹ * w * v) * v⁻¹ = w by group] at this

theorem bf_ne {a b : B} (h : (coxeterGraph M).Adj a b) : bf (simpleRoot b) (simpleRoot a) ≠ 0 := by
  obtain ⟨h1, h2⟩ := (adj_iff b a).1 h.symm
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  refine neg_ne_zero.2 (ne_of_gt ?_)
  have h3 : M b a ≠ 1 := M.off_diagonal b a h1
  rcases Nat.eq_zero_or_pos (M b a) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero, Real.cos_zero]; exact one_pos
  · have h4 : (3 : ℝ) ≤ M b a := by exact_mod_cast (show 3 ≤ M b a by omega)
    have h5 : 0 < Real.pi / M b a := div_pos Real.pi_pos (by linarith)
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith [Real.pi_pos]

theorem Vc_inv (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {i : B} (hi : i ∈ zw cs p v) : PInv cs p (Vc cs (zw cs p v) v i) := by
  refine inv_of_refl cs hv fun j hj z hz => ?_
  rw [refl_ap]
  by_cases hji : j ∈ cmp M (zw cs p v) i
  · exact Submodule.sub_mem _ hz (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩))
  · have : bf (simpleRoot j) (ρ v⁻¹ z) = 0 := by
      unfold Vc at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        dsimp only
        rw [rinv]
        have hne : j ≠ l := fun h => hji (h ▸ hl)
        by_contra h0
        have hM : M j l ≠ 2 := fun h2 => h0 (by rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; simp)
        exact hji (Relation.ReflTransGen.tail hl ⟨hj, ((adj_iff j l).2 ⟨hne, hM⟩).symm⟩)
      | zero => rw [map_zero, map_zero]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    rw [this, mul_zero, zero_smul, sub_zero]; exact hz

theorem Vc_le (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {Z : Submodule ℝ (B →₀ ℝ)} (hZ : PInv cs p Z) (hm : PMov cs p Z) : ∃ i ∈ zw cs p v, Vc cs (zw cs p v) v i ≤ Z := by
  obtain ⟨z, hz, w, hw, hne⟩ := hm
  have h1 : ∃ j ∈ zw cs p v, bf (simpleRoot j) (ρ v⁻¹ z) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (fixed_of_refl cs hv h w hw)
  obtain ⟨j, hj, h0⟩ := h1
  have hs : ∀ l ∈ zw cs p v, ∀ y ∈ Z, bf (simpleRoot l) (ρ v⁻¹ y) ≠ 0 → ρ v (simpleRoot l) ∈ Z := by
    intro l hl y hy h2
    have h3 := hZ _ (refl_stab cs hv hl) y hy
    rw [refl_ap] at h3
    have h4 := Submodule.sub_mem _ hy h3
    rw [sub_sub_cancel] at h4
    exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero h2)).1 h4
  refine ⟨j, hj, Submodule.span_le.2 ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  change ρ v (simpleRoot l) ∈ Z
  induction hl with
  | refl => exact hs j hj z hz h0
  | tail h2 h3 ih => exact hs _ h3.1 _ ih (by rw [rinv]; exact bf_ne h3.2)

theorem mem_Vc {J : Set B} {i j : B} (h : ρ v (simpleRoot j) ∈ Vc cs J v i) : j ∈ cmp M J i := by
  by_contra hj
  have h1 : ∀ z ∈ Vc cs J v i, (ρ v⁻¹ z) j = 0 := by
    intro z hz
    unfold Vc at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      dsimp only
      rw [rinv]
      have : l ≠ j := fun h => hj (h ▸ hl)
      simp [simpleRoot, this]
    | zero => rw [map_zero]; rfl
    | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  have h2 := h1 _ h
  rw [rinv] at h2
  simp [simpleRoot] at h2

theorem Vc_mov (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {i : B} (hi : i ∈ zw cs p v) : PMov cs p (Vc cs (zw cs p v) v i) := by
  refine ⟨ρ v (simpleRoot i), Submodule.subset_span ⟨i, Relation.ReflTransGen.refl, rfl⟩, _, refl_stab cs hv hi, fun h => ?_⟩
  rw [refl_ap, rinv, F16.Glue.geometricForm_simpleRoot_self] at h
  have h1 := sub_eq_self.1 h
  rw [smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · have := congrArg (ρ v⁻¹) h1
    rw [rinv, map_zero] at this
    have := DFunLike.congr_fun this i
    simp [simpleRoot] at this

theorem Vc_min (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) {i : B} (hi : i ∈ zw cs p v) : ∀ Z' ≤ Vc cs (zw cs p v) v i, PInv cs p Z' → PMov cs p Z' → Z' = Vc cs (zw cs p v) v i := by
  intro Z' hle h1 h2
  obtain ⟨j, hj, h3⟩ := Vc_le cs hv h1 h2
  have h4 : j ∈ cmp M (zw cs p v) i := mem_Vc cs (hle (h3 (Submodule.subset_span ⟨j, Relation.ReflTransGen.refl, rfl⟩)))
  refine le_antisymm hle ?_
  have : Vc cs (zw cs p v) v j = Vc cs (zw cs p v) v i := by unfold Vc; rw [cmp_eq hi h4]
  rw [← this]; exact h3

theorem rho_inj (v : W) : Function.Injective (ρ v) := fun x y h => by have := congrArg (ρ v⁻¹) h; rwa [rinv, rinv] at this

open Classical in
theorem rank_span (v : W) (S : Finset B) : Module.finrank ℝ (Submodule.span ℝ ((fun j => ρ v (simpleRoot j)) '' (S : Set B))) = S.card := by
  have h1 : LinearIndependent ℝ (fun j : B => (simpleRoot j : B →₀ ℝ)) := Finsupp.linearIndependent_single_one ℝ B
  have h2 : LinearIndependent ℝ (fun j : B => ρ v (simpleRoot j)) := h1.map' (ρ v) (LinearMap.ker_eq_bot.2 (rho_inj cs v))
  have h3 : LinearIndependent ℝ (fun j : S => ρ v (simpleRoot (j : B))) := h2.comp _ Subtype.val_injective
  have h4 := finrank_span_eq_card h3
  rw [Fintype.card_coe] at h4
  have h5 : Set.range (fun j : S => ρ v (simpleRoot (j : B))) = (fun j => ρ v (simpleRoot j)) '' (S : Set B) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  rw [← h5]; exact h4

open Classical in
/-- the even part is the span of the nodes with an even component -/
theorem Vev_eq (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) : Vev cs p = Submodule.span ℝ ((fun j => ρ v (simpleRoot j)) '' ((Finset.univ.filter fun j => j ∈ zw cs p v ∧ Even (Finset.univ.filter fun l => l ∈ cmp M (zw cs p v) j).card : Finset B) : Set B)) := by
  have hrk : ∀ i, Module.finrank ℝ (Vc cs (zw cs p v) v i) = (Finset.univ.filter fun l => l ∈ cmp M (zw cs p v) i).card := fun i => by
    have : ((Finset.univ.filter fun l => l ∈ cmp M (zw cs p v) i : Finset B) : Set B) = cmp M (zw cs p v) i := by ext l; simp
    rw [← rank_span cs v, this]; rfl
  refine le_antisymm (sSup_le fun Z hZ => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hZ
    obtain ⟨i, hi, hle⟩ := Vc_le cs hv h1 h2
    have h5 := h3 _ hle (Vc_inv cs hv hi) (Vc_mov cs hv hi)
    rw [← h5, hrk] at h4
    rw [← h5]
    refine Submodule.span_mono (Set.image_mono fun l hl => ?_)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, cmp_sub hi hl, ?_⟩)
    rw [cmp_eq hi hl]; exact h4
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    exact (le_sSup (show Vc cs (zw cs p v) v j ∈ _ from ⟨Vc_inv cs hv h1, Vc_mov cs hv h1, Vc_min cs hv h1, by rw [hrk]; exact h2⟩) :
      Vc cs (zw cs p v) v j ≤ Vev cs p) (Submodule.subset_span ⟨j, Relation.ReflTransGen.refl, rfl⟩)

theorem Vev_even (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) : Even (Module.finrank ℝ (Vev cs p)) := by
  classical
  rw [Vev_eq cs hv, rank_span]
  set E := Finset.univ.filter fun j => j ∈ zw cs p v ∧ Even (Finset.univ.filter fun l => l ∈ cmp M (zw cs p v) j).card with hE
  rw [Finset.card_eq_sum_card_image (fun j => cmp M (zw cs p v) j) E]
  refine Finset.even_sum _ fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
  have : (E.filter fun j => cmp M (zw cs p v) j = cmp M (zw cs p v) i) = Finset.univ.filter fun l => l ∈ cmp M (zw cs p v) i := by
    ext l
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; rw [← h]; exact Relation.ReflTransGen.refl
    · intro h
      exact ⟨⟨cmp_sub h1 h, by rw [cmp_eq h1 h]; exact h2⟩, cmp_eq h1 h⟩
  rw [this]; exact h2

variable {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)}

theorem Vev_map (hgn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, g (ρ w y) = ρ w' (g y)) (hgn' : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, ρ w (g y) = g (ρ w' y)) : ∀ z ∈ Vev cs p, g z ∈ Vev cs p := by
  suffices h : (Vev cs p).map (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ≤ Vev cs p from fun z hz => h ⟨z, hz, rfl⟩
  unfold Vev
  rw [Submodule.map_le_iff_le_comap]
  refine sSup_le fun Z hZ => ?_
  rw [← Submodule.map_le_iff_le_comap]
  obtain ⟨h1, ⟨z, hz, w, hw, hne⟩, h3, h4⟩ := hZ
  refine le_sSup ⟨?_, ?_, ?_, ?_⟩
  · rintro w hw _ ⟨y, hy, rfl⟩
    obtain ⟨w', hw', h5⟩ := hgn' w hw
    exact ⟨ρ w' y, h1 w' hw' y hy, (h5 y).symm⟩
  · obtain ⟨w', hw', h5⟩ := hgn w hw
    exact ⟨g z, ⟨z, hz, rfl⟩, w', hw', fun h => hne (g.injective ((h5 z).trans h))⟩
  · intro Z' hle h5 h6
    have h7 : Z'.comap (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) = Z := by
      refine h3 _ ?_ ?_ ?_
      · intro y hy
        obtain ⟨y', hy', h8⟩ := hle hy
        rwa [← g.injective h8]
      · intro w hw y hy
        obtain ⟨w', hw', h8⟩ := hgn w hw
        change g (ρ w y) ∈ Z'
        rw [h8]; exact h5 w' hw' _ hy
      · obtain ⟨y, hy, w, hw, hne'⟩ := h6
        obtain ⟨w', hw', h8⟩ := hgn' w hw
        refine ⟨g.symm y, by change g (g.symm y) ∈ Z'; rw [g.apply_symm_apply]; exact hy, w', hw', fun h => hne' ?_⟩
        have := h8 (g.symm y)
        rw [g.apply_symm_apply, h, g.apply_symm_apply] at this
        exact this
    rw [← h7]
    exact (Submodule.map_comap_eq_of_surjective (f := (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) g.surjective Z').symm
  · rw [LinearEquiv.finrank_map_eq g Z]; exact h4

/-- a vector of `N` is orthogonal to the even part, if `N` has dimension at most 1 -/
theorem perp_even (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) (hgi : ∀ x y, bf (g x) (g y) = bf x y) (hgn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, g (ρ w y) = ρ w' (g y)) (hgn' : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, ρ w (g y) = g (ρ w' y)) (hN : ∀ x x', x ≠ 0 → g (g x) = x → Perp cs p x → g (g x') = x' → Perp cs p x' → ∃ c : ℝ, x' = c • x) {x : B →₀ ℝ} (hx : g (g x) = x) :
    ∀ y ∈ Vev cs p, bf y x = 0 := by
  classical
  have hpos := fun (z : B →₀ ℝ) (hz : z ≠ 0) => F16.Glue.geometricForm_pos cs z hz
  have hcomm := fun x y => F16.Glue.geometricForm_comm (M := M) x y
  have hmap := Vev_map cs hgn hgn'
  have hperp : ∀ y ∈ Vev cs p, Perp cs p y := by
    intro y hy u hu
    rw [Vev_eq cs hv] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      have h2 := hu _ (refl_stab cs hv h1)
      rw [refl_ap] at h2
      have h3 := sub_eq_self.1 h2
      rw [smul_eq_zero] at h3
      dsimp only
      rcases h3 with h3 | h3
      · rw [bf_inv, hcomm]; linarith
      · rw [h3, map_zero]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  -- the kernel of `g² - 1` on the even part is 0
  have hker : ∀ y ∈ Vev cs p, g (g y) = y → y = 0 := by
    intro y hy hgy
    by_contra hy0
    set K : Submodule ℝ (B →₀ ℝ) := LinearMap.ker ((g : Module.End ℝ (B →₀ ℝ)) * (g : Module.End ℝ (B →₀ ℝ)) - 1) ⊓ Vev cs p with hK
    have h1 := HXT38.nonreal_even bf hcomm hpos (g : Module.End ℝ (B →₀ ℝ)) hgi (Vev cs p) hmap
    rw [← hK] at h1
    have h2 : Module.finrank ℝ K ≤ Module.finrank ℝ (Vev cs p) := Submodule.finrank_mono inf_le_right
    have h3 : Even (Module.finrank ℝ K) := by
      have h4 := Vev_even cs hv
      rcases h1 with ⟨a, ha⟩; rcases h4 with ⟨b, hb⟩
      exact ⟨b - a, by omega⟩
    have hmem : ∀ z, z ∈ K ↔ g (g z) = z ∧ z ∈ Vev cs p := fun z => by
      rw [hK, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
    have h5 : Module.finrank ℝ K ≤ 1 := by
      refine finrank_le_one (⟨y, (hmem y).2 ⟨hgy, hy⟩⟩ : K) fun z => ?_
      obtain ⟨h6, h7⟩ := (hmem z).1 z.2
      obtain ⟨c, hc⟩ := hN y z hy0 hgy (hperp y hy) h6 (hperp z h7)
      exact ⟨c, Subtype.ext hc.symm⟩
    have h6 : 0 < Module.finrank ℝ K := Nat.pos_of_ne_zero fun h => by
      have h7 := (hmem y).2 ⟨hgy, hy⟩
      rw [Submodule.finrank_eq_zero.1 h] at h7
      exact hy0 ((Submodule.mem_bot ℝ).1 h7)
    rcases h3 with ⟨a, ha⟩
    omega
  -- the orthogonal projection to the even part
  have hrefl : LinearMap.BilinForm.IsRefl bf := fun x y h => by rw [hcomm]; exact h
  have hcpl : IsCompl (Vev cs p) (LinearMap.BilinForm.orthogonal bf (Vev cs p)) := by
    refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl).2 (Submodule.disjoint_def.2 fun y hy hy' => ?_)
    by_contra hy0
    exact (hpos y hy0).ne' (LinearMap.BilinForm.mem_orthogonal_iff.1 hy' y hy)
  have hsurj : ∀ y ∈ Vev cs p, ∃ y' ∈ Vev cs p, g (g y') = y := by
    have h1 : (Vev cs p).map (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) = Vev cs p :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 hmap) (LinearEquiv.finrank_map_eq g _)
    have h2 : ∀ y ∈ Vev cs p, ∃ y' ∈ Vev cs p, g y' = y := fun y hy => by rw [← h1] at hy; exact hy
    intro y hy
    obtain ⟨y₁, h3, rfl⟩ := h2 y hy
    obtain ⟨y₂, h4, rfl⟩ := h2 y₁ h3
    exact ⟨y₂, h4, rfl⟩
  obtain ⟨xe, hxe, xo, hxo, hsum⟩ := Submodule.mem_sup.1 (hcpl.sup_eq_top ▸ (Submodule.mem_top : x ∈ ⊤))
  have hxo' : ∀ y ∈ Vev cs p, bf y xo = 0 := fun y hy => LinearMap.BilinForm.mem_orthogonal_iff.1 hxo y hy
  have hz : xe - g (g xe) = 0 := by
    have h1 : xe - g (g xe) = g (g xo) - xo := by
      have : g (g xe) + g (g xo) = xe + xo := by rw [← map_add, ← map_add, hsum, hx]
      rw [sub_eq_sub_iff_add_eq_add, ← this]; abel
    have h2 : xe - g (g xe) ∈ Vev cs p := Submodule.sub_mem _ hxe (hmap _ (hmap _ hxe))
    by_contra h0
    refine (hpos _ h0).ne' ?_
    nth_rewrite 2 [h1]
    rw [map_sub, hxo' _ h2, sub_zero]
    obtain ⟨y', hy', h3⟩ := hsurj _ h2
    rw [← h3, hgi, hgi, hxo' _ hy']
  have hxe0 := hker xe hxe (sub_eq_zero.1 hz).symm
  intro y hy
  rw [← hsum, hxe0, zero_add]; exact hxo' y hy

theorem colour_ok (hv : ∀ i, 0 ≤ bf (simpleRoot i) (ρ v⁻¹ p)) (hgi : ∀ x y, bf (g x) (g y) = bf x y) (hgn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, g (ρ w y) = ρ w' (g y)) (hgn' : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, ρ w (g y) = g (ρ w' y)) (hN : ∀ x x', x ≠ 0 → g (g x) = x → Perp cs p x → g (g x') = x' → Perp cs p x' → ∃ c : ℝ, x' = c • x) {x : B →₀ ℝ} (hx : g (g x) = x)
    {i : B} (hi : bf (simpleRoot i) (ρ v⁻¹ p) = 0) (hix : bf (simpleRoot i) (ρ v⁻¹ x) ≠ 0) : χ.colour (opp cs (zw cs p v) i) = χ.colour i := by
  classical
  set J := zw cs p v with hJ
  have hiJ : i ∈ J := hi
  set C : Finset B := Finset.univ.filter fun l => l ∈ cmp M J i with hC
  have hodd : ¬ Even C.card := by
    intro h
    refine hix ?_
    rw [bf_inv, inv_inv]
    refine perp_even cs hv hgi hgn hgn' hN hx _ ?_
    rw [Vev_eq cs hv]
    exact Submodule.subset_span ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiJ, h⟩), rfl⟩
  have hfin := F27.Glue.finite_parabolic cs J
  have hspec := F27.Glue.opp_spec cs J hfin
  have hoo : ∀ l ∈ J, opp cs J (opp cs J l) = l := hspec.2.1
  have hMo : ∀ a ∈ J, ∀ b ∈ J, M (opp cs J a) (opp cs J b) = M a b := hspec.2.2
  have hoJ : ∀ l ∈ J, opp cs J l ∈ J := fun l hl => (hspec.1 l hl).1
  -- the opposition keeps the component
  have hoC : ∀ l ∈ cmp M J i, opp cs J l ∈ cmp M J i := by
    intro l hl
    have hlJ := cmp_sub hiJ hl
    have h1 : ρ (v * longest cs J * v⁻¹) p = p := by
      rw [stab_iff cs hv, show v⁻¹ * (v * longest cs J * v⁻¹) * v = longest cs J by group]
      exact F27.Glue.longest_mem_parabolic cs J
    have h2 := Vc_inv cs hv hiJ _ h1 _ (Submodule.subset_span ⟨l, hl, rfl⟩ : ρ v (simpleRoot l) ∈ Vc cs J v i)
    rw [rmul, rinv, rmul, (show ρ (longest cs J) (simpleRoot l) = -simpleRoot (opp cs J l) from (F27.Glue.longest_simpleRoot_parabolic cs J hfin hlJ).2), map_neg] at h2
    exact mem_Vc cs ((Submodule.neg_mem_iff _).1 h2)
  have hcadj : ∀ a b : B, (coxeterGraph M).Adj a b → χ.colour a ≠ χ.colour b := fun a b h => F16.Glue.colour_ne_of_adj χ h
  -- the change of the colour is constant on the component
  have hconst : ∀ l ∈ cmp M J i, (χ.colour (opp cs J l) = χ.colour l ↔ χ.colour (opp cs J i) = χ.colour i) := by
    intro l hl
    induction hl with
    | refl => exact Iff.rfl
    | @tail a b h1 h2 ih =>
      rw [← ih]
      have haJ := cmp_sub hiJ h1
      have h3 := hcadj a b h2.2
      have h4 : χ.colour (opp cs J a) ≠ χ.colour (opp cs J b) := hcadj _ _ ((adj_iff _ _).2 ⟨fun h => ((adj_iff a b).1 h2.2).1 (by rw [← hoo a haJ, h, hoo b h2.1]), by
        rw [hMo a haJ b h2.1]; exact ((adj_iff a b).1 h2.2).2⟩)
      cases h5 : χ.colour a <;> cases h6 : χ.colour b <;> cases h7 : χ.colour (opp cs J a) <;> cases h8 : χ.colour (opp cs J b) <;> simp_all
  by_contra hne
  refine hodd ((ZMod.natCast_eq_zero_iff_even).1 ?_)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun l _ => opp cs J l) ?_ ?_ ?_ ?_
  · intro l _; decide
  · intro l hl _ h
    exact hne ((hconst l (Finset.mem_filter.1 hl).2).1 (by rw [h]))
  · intro l hl; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hoC l (Finset.mem_filter.1 hl).2⟩
  · intro l hl; exact hoo l (cmp_sub hiJ (Finset.mem_filter.1 hl).2)

end Opp
end SGX

/-! ### Part SXS -/

namespace SGX
open F1

section Sph
variable {V : Type} [LinearOrder V]

theorem sphere_cm {Ψ : Finset (Finset V)} {N : ℤ} (h : IsHomologySphere Ψ N) : IsCM Ψ := by
  refine ⟨h.1, fun s hs i hi => (h.2 s hs i).2 fun hN => ?_⟩
  have h1 : (((link Ψ s).sup Finset.card : ℕ) : ℤ) ≤ N + 1 - s.card := by
    have h2 : (link Ψ s).sup Finset.card ≤ (N + 1 - s.card).toNat := Finset.sup_le fun t ht => by
      unfold link at ht
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 ht
      have h5 := F1.Sphere.sphere_card_le Ψ N h _ h4
      rw [Finset.card_union_of_disjoint h3] at h5
      push_cast at h5; omega
    have h3 := F1.Sphere.sphere_card_le Ψ N h s hs
    omega
  unfold dim at hi
  omega

theorem wall_two {Ψ : Finset (Finset V)} {N : ℤ} (h : IsHomologySphere Ψ N) {S : Finset V} (hS : S ∈ Ψ) (hc : (S.card : ℤ) = N) :
    (Ψ.filter fun T => S ⊆ T ∧ (T.card : ℤ) = N + 1).card = 2 := by
  have hl := F1.Sphere.sphere_link Ψ N S h hS
  rw [hc, sub_self] at hl
  have hle := F1.Sphere.sphere_card_le _ _ hl
  have h1 := euler_homology (link Ψ S) hl.1 1 (fun s hs => by have := hle s hs; push_cast at this; omega)
  have h0 : (∅ : Finset V) ∈ link Ψ S := hl.1.1
  have h2 : ∀ k ∈ Finset.range (1 + 1), (Module.finrank ℤ (homology (link Ψ S) ((k : ℤ) - 1)) : ℤ) = if k = 1 then 1 else 0 := by
    intro k _
    have h3 := hl.2 ∅ h0 ((k : ℤ) - 1)
    rw [F1.Sphere.link_empty] at h3
    split_ifs with hk
    · obtain ⟨e⟩ := h3.1 (by rw [hk]; simp)
      rw [e.finrank_eq]; simp
    · have := h3.2 (by simp; omega)
      rw [Module.finrank_zero_of_subsingleton]; rfl
  rw [Finset.sum_congr rfl fun k hk => by rw [h2 k hk]] at h1
  have h3 : LCTRE.rchi (link Ψ S) = 1 := by rw [h1]; decide
  have h4 : link Ψ S = insert ∅ ((link Ψ S).filter fun t => t.card = 1) := by
    ext t
    rw [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro ht
      have := hle t ht
      rcases Nat.eq_zero_or_pos t.card with h5 | h5
      · exact Or.inl (Finset.card_eq_zero.1 h5)
      · exact Or.inr ⟨ht, by push_cast at this; omega⟩
    · rintro (rfl | ⟨h5, -⟩)
      · exact h0
      · exact h5
  unfold LCTRE.rchi at h3
  rw [h4, Finset.sum_insert (by simp), Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]] at h3
  simp only [Finset.card_empty, pow_zero, pow_one, neg_neg, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h5 : ((link Ψ S).filter fun t => t.card = 1).card = 2 := by omega
  rw [← h5]
  refine Finset.card_bij' (fun t _ => t \ S) (fun t _ => t ∪ S) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h6, h7, h8⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · unfold link
      exact Finset.mem_filter.2 ⟨h.1.2 t h6 _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h7]; exact h6⟩
    · have := Finset.card_sdiff_add_card_eq_card h7
      omega
  · intro t ht
    obtain ⟨h6, h7⟩ := Finset.mem_filter.1 ht
    unfold link at h6
    obtain ⟨h8, h9, h10⟩ := Finset.mem_filter.1 h6
    refine Finset.mem_filter.2 ⟨h10, Finset.subset_union_right, ?_⟩
    rw [Finset.card_union_of_disjoint h9, h7]; push_cast; omega
  · intro t ht
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.1 ht).2.1
  · intro t ht
    obtain ⟨h6, h7⟩ := Finset.mem_filter.1 ht
    unfold link at h6
    obtain ⟨h8, h9, h10⟩ := Finset.mem_filter.1 h6
    rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint h9

theorem mem_fc {Δ : Finset (Finset V)} {s : Finset V} : s ∈ facets Δ ↔ s ∈ Δ ∧ ∀ t ∈ Δ, s ⊆ t → s = t := by
  unfold facets; exact Finset.mem_filter

theorem chain_const {Ψ : Finset (Finset V)} (h : IsCM Ψ) (c : Finset V → ℕ)
    (hc : ∀ F ∈ facets Ψ, ∀ G ∈ facets Ψ, (F ∩ G).card + 1 = F.card → (F ∩ G).card + 1 = G.card → c F = c G) :
    ∀ F ∈ facets Ψ, ∀ G ∈ facets Ψ, c F = c G := by
  have hsub : ∀ s ∈ Ψ, s ⊆ F11.verts Ψ := F11.Iso.subset_verts_of_isComplex Ψ h.1
  have hR : IsCM (F11.Iso.res Ψ) := by
    have h1 := h
    rw [← F11.Iso.push_res Ψ hsub] at h1
    exact (F10.Stellar.push_isCM_iff _ _).1 h1
  have hSC := F24.OptCplx.isCM_stronglyConnected (F11.Iso.res Ψ) hR
  set f : F11.verts Ψ ↪ V := Function.Embedding.subtype (· ∈ F11.verts Ψ) with hf
  have hmem : ∀ w : Finset (F11.verts Ψ), w ∈ F11.Iso.res Ψ ↔ w.map f ∈ Ψ := F11.Iso.mem_res Ψ hsub
  have hlift : ∀ s ∈ Ψ, ∃ w : Finset (F11.verts Ψ), w.map f = s := fun s hs => ⟨s.subtype _, by rw [hf]; exact F11.Iso.map_subtype_of_subset (hsub s hs)⟩
  have hfac : ∀ w : Finset (F11.verts Ψ), w ∈ F1.facets (F11.Iso.res Ψ) ↔ w.map f ∈ facets Ψ := by
    intro w
    rw [mem_fc, mem_fc, hmem]
    refine and_congr_right fun _ => ⟨fun h1 t ht hwt => ?_, fun h1 t ht hwt => ?_⟩
    · obtain ⟨u, rfl⟩ := hlift t ht
      rw [h1 u ((hmem u).2 ht) (Finset.map_subset_map.1 hwt)]
    · exact Finset.map_injective f (h1 _ ((hmem t).1 ht) (Finset.map_subset_map.2 hwt))
  intro F hF G hG
  obtain ⟨F', rfl⟩ := hlift F (Finset.mem_filter.1 hF).1
  obtain ⟨G', rfl⟩ := hlift G (Finset.mem_filter.1 hG).1
  have h2 := hSC F' ((hfac F').2 hF) G' ((hfac G').2 hG)
  clear hG
  induction h2 with
  | refl => rfl
  | tail h3 h4 ih =>
    rw [ih]
    obtain ⟨h5, h6, h7, h8⟩ := h4
    refine hc _ ((hfac _).1 h5) _ ((hfac _).1 h6) ?_ ?_
    · rw [← Finset.map_inter, Finset.card_map, Finset.card_map]; convert h7
    · rw [← Finset.map_inter, Finset.card_map, Finset.card_map]; convert h8

end Sph
end SGX

/-! ### Part SXE -/

namespace SGX
open F1 F16 F74 F76 L90SPH ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

theorem inv_card {α : Type} [DecidableEq α] (E : Finset α) (f : α → α) (h1 : ∀ a ∈ E, f a ∈ E) (h2 : ∀ a ∈ E, f (f a) = a) :
    ((E.filter fun a => f a = a).card : ZMod 2) = (E.card : ZMod 2) := by
  rw [← Finset.card_filter_add_card_filter_not (s := E) (fun a => f a = a)]
  push_cast
  have : ((E.filter fun a => ¬ f a = a).card : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun a _ => f a) ?_ ?_ ?_ ?_
    · intro a _; decide
    · intro a ha _; exact (Finset.mem_filter.1 ha).2
    · intro a ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨h1 a h3, fun h => h4 (by rw [h2 a h3] at h; exact h.symm)⟩
    · intro a ha; exact h2 a (Finset.mem_filter.1 ha).1
  rw [this, add_zero]

theorem fle {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] (F : Submodule ℝ U) (h : Module.finrank ℝ F ≤ 1) : ∃ f : U, f ∈ F ∧ ∀ z ∈ F, ∃ c : ℝ, c • f = z := by
  obtain ⟨f, hf⟩ := finrank_le_one_iff.1 h
  exact ⟨f, f.2, fun z hz => by obtain ⟨c, hc⟩ := hf ⟨z, hz⟩; exact ⟨c, congrArg Subtype.val hc⟩⟩

theorem inv_odd' {ι : Type} [LinearOrder ι] {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {r : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan ⊤ r Φ)
    {θ : ι → ι} {L : U →ₗ[ℝ] U} (hρ : ∀ c ∈ Φ, ∀ a ∈ c, r (θ a) = L (r a)) (hΦ : ∀ c ∈ Φ, c.image θ ∈ Φ)
    {G : Finset ι} (hG : G ∈ Φ) (hθ : G.image θ = G) : ((Φ.filter fun H => H.image θ = H ∧ G ⊆ H).card : ZMod 2) = 1 := inv_odd hF hρ hΦ hG hθ

/-- the antilinear map `z ↦ exp(iφ) g conj(z)` of `V ⊗ ℂ = V × V` -/
noncomputable def cL {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  rotL B φ ∘ₗ LinearMap.prodMap (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (-(g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)))

theorem cL_apply {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    cL g φ z = (Real.cos φ • g z.1 + Real.sin φ • g z.2, Real.sin φ • g z.1 - Real.cos φ • g z.2) := by
  refine Prod.ext ?_ ?_
  · change Real.cos φ • g z.1 - Real.sin φ • (-g z.2) = _; rw [smul_neg, sub_neg_eq_add]
  · change Real.sin φ • g z.1 + Real.cos φ • (-g z.2) = _; rw [smul_neg, ← sub_eq_add_neg]

theorem cL_sq {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : cL g φ (cL g φ z) = (g (g z.1), g (g z.2)) := by
  have h := Real.sin_sq_add_cos_sq φ
  rw [cL_apply, cL_apply]
  simp only [map_add, map_sub, map_smul]
  refine Prod.ext ?_ ?_
  · dsimp only
    calc _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) • g (g z.1) := by module
      _ = _ := by rw [h, one_smul]
  · dsimp only
    calc _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) • g (g z.2) := by module
      _ = _ := by rw [h, one_smul]

section Wall
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M
local notation "ΞΞ" => Xi cs χ ω k
local notation "VV" => (B →₀ ℝ) × (B →₀ ℝ)

/-- `τ` is the action on the vertices of the doubled complex of `z ↦ exp(iφ) g conj(z)`, `g` an isometry that normalises `W` -/
structure IsAntiMap (τ : XiVtx B → XiVtx B) (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) : Prop where
  ray : ∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay χ k (τ a) = cL g φ (xiRay χ k a)
  face : ∀ c ∈ ΞΞ, c.image τ ∈ ΞΞ
  half : ∀ v, (τ v).half = v.half
  iso : ∀ x y, bf (g x) (g y) = bf x y
  nor : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)
  nor' : ∀ w : W, ∃ w' : W, ∀ y, ρ w (g y) = g (ρ w' y)

variable {ω k}

theorem perp_add {p x y : B →₀ ℝ} (hx : Perp cs p x) (hy : Perp cs p y) : Perp cs p (x + y) := fun u hu => by rw [map_add, hx u hu, hy u hu, add_zero]
theorem perp_smul {p x : B →₀ ℝ} (c : ℝ) (hx : Perp cs p x) : Perp cs p (c • x) := fun u hu => by rw [map_smul, hx u hu, smul_zero]

/-- fixed vectors of `L` with both parts fixed by the stabiliser of `p` -/
noncomputable def FX (L : VV →ₗ[ℝ] VV) (p : B →₀ ℝ) : Submodule ℝ VV where
  carrier := {z | L z = z ∧ ∀ w : W, ρ w p = p → ρ w z.1 = z.1 ∧ ρ w z.2 = z.2}
  add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1], fun w hw => ⟨by rw [Prod.fst_add, map_add, (ha.2 w hw).1, (hb.2 w hw).1], by rw [Prod.snd_add, map_add, (ha.2 w hw).2, (hb.2 w hw).2]⟩⟩
  zero_mem' := ⟨map_zero _, fun w _ => ⟨map_zero _, map_zero _⟩⟩
  smul_mem' := fun c a ha => ⟨by rw [map_smul, ha.1], fun w hw => ⟨by rw [Prod.smul_fst, map_smul, (ha.2 w hw).1], by rw [Prod.smul_snd, map_smul, (ha.2 w hw).2]⟩⟩

/-- fixed vectors of `L` with both parts orthogonal to the fixed space of the stabiliser of `p` -/
noncomputable def FN (L : VV →ₗ[ℝ] VV) (p : B →₀ ℝ) : Submodule ℝ VV where
  carrier := {z | L z = z ∧ Perp cs p z.1 ∧ Perp cs p z.2}
  add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1], perp_add cs ha.2.1 hb.2.1, perp_add cs ha.2.2 hb.2.2⟩
  zero_mem' := ⟨map_zero _, fun _ _ => map_zero _, fun _ _ => map_zero _⟩
  smul_mem' := fun c a ha => ⟨by rw [map_smul, ha.1], perp_smul cs c ha.2.1, perp_smul cs c ha.2.2⟩

theorem FN_le (L : VV →ₗ[ℝ] VV) (p : B →₀ ℝ) : Module.finrank ℝ (FX cs L p) + Module.finrank ℝ (FN cs L p) ≤ Module.finrank ℝ (LinearMap.ker (L - 1)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (FX cs L p) (FN cs L p)
  have h2 : FX cs L p ⊓ FN cs L p = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨h3, h4⟩
    exact (Submodule.mem_bot ℝ).2 (Prod.ext (perp_fix cs h4.2.1 fun w hw => (h3.2 w hw).1) (perp_fix cs h4.2.2 fun w hw => (h3.2 w hw).2))
  rw [h2, finrank_bot, add_zero] at h1
  rw [← h1]
  refine Submodule.finrank_mono (sup_le ?_ ?_)
  · intro z hz; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; exact hz.1
  · intro z hz; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; exact hz.1

/-- the space of the fixed vectors of `g²` orthogonal to the fixed space of `P` has dimension at most 1 -/
theorem N_le {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {φ : ℝ} {p : B →₀ ℝ} (hiso : ∀ x y, bf (g x) (g y) = bf x y)
    (hgn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, g (ρ w y) = ρ w' (g y))
    (h1 : Module.finrank ℝ (FN cs (cL g φ) p) ≤ 1) :
    ∀ x x', x ≠ 0 → g (g x) = x → Perp cs p x → g (g x') = x' → Perp cs p x' → ∃ c : ℝ, x' = c • x := by
  obtain ⟨f, -, hf⟩ := fle (FN cs (cL g φ) p) h1
  have hgp : ∀ y, Perp cs p y → Perp cs p (g y) := by
    intro y hy u hu
    have h2 := hy (g.symm u) fun w hw => by
      obtain ⟨w', hw', h3⟩ := hgn w hw
      apply g.injective
      rw [h3, g.apply_symm_apply, hu w' hw']
    rw [← hiso, g.apply_symm_apply] at h2
    exact h2
  have key : ∀ y, g (g y) = y → Perp cs p y → ∃ α γ : ℝ, y = α • f.1 + γ • f.2 ∧ α • f.2 = γ • f.1 := by
    intro y hy hpy
    set c := Real.cos φ with hc
    set s := Real.sin φ with hs
    have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have m1 : ((y + c • g y, s • g y) : VV) ∈ FN cs (cL g φ) p := by
      refine ⟨?_, perp_add cs hpy (perp_smul cs _ (hgp y hpy)), perp_smul cs _ (hgp y hpy)⟩
      rw [cL_apply]
      simp only [map_add, map_smul, hy, ← hc, ← hs]
      refine Prod.ext ?_ ?_
      · dsimp only
        calc _ = c • g y + (s ^ 2 + c ^ 2) • y := by module
          _ = _ := by rw [hcs, one_smul, add_comm]
      · dsimp only; module
    have m2 : ((s • g y, y - c • g y) : VV) ∈ FN cs (cL g φ) p := by
      refine ⟨?_, perp_smul cs _ (hgp y hpy), by rw [sub_eq_add_neg, ← neg_smul]; exact perp_add cs hpy (perp_smul cs _ (hgp y hpy))⟩
      rw [cL_apply]
      simp only [map_sub, map_smul, hy, ← hc, ← hs]
      refine Prod.ext ?_ ?_
      · dsimp only; module
      · dsimp only
        calc _ = (s ^ 2 + c ^ 2) • y - c • g y := by module
          _ = _ := by rw [hcs, one_smul]
    obtain ⟨a, ha'⟩ := hf _ m1
    obtain ⟨b, hb'⟩ := hf _ m2
    have a1 : a • f.1 = y + c • g y := congrArg Prod.fst ha'
    have a2 : a • f.2 = s • g y := congrArg Prod.snd ha'
    have b1 : b • f.1 = s • g y := congrArg Prod.fst hb'
    have b2 : b • f.2 = y - c • g y := congrArg Prod.snd hb'
    refine ⟨a / 2, b / 2, ?_, ?_⟩
    · calc y = (1 / 2 : ℝ) • ((y + c • g y) + (y - c • g y)) := by module
        _ = _ := by rw [← a1, ← b2]; module
    · calc (a / 2) • f.2 = (1 / 2 : ℝ) • (a • f.2) := by module
        _ = (1 / 2 : ℝ) • (b • f.1) := by rw [a2, b1]
        _ = _ := by module
  intro x x' hx0 hx hpx hx' hpx'
  obtain ⟨α, γ, e1, e2⟩ := key x hx hpx
  obtain ⟨α', γ', e1', -⟩ := key x' hx' hpx'
  have hs : α ^ 2 + γ ^ 2 ≠ 0 := by
    intro h
    have h3 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg γ]
    have h4 : γ = 0 := by nlinarith [sq_nonneg α, sq_nonneg γ]
    exact hx0 (by rw [e1, h3, h4, zero_smul, zero_smul, add_zero])
  have f1 : α • x = (α ^ 2 + γ ^ 2) • f.1 := by
    calc α • x = α ^ 2 • f.1 + γ • (α • f.2) := by rw [e1]; module
      _ = _ := by rw [e2]; module
  have f2 : γ • x = (α ^ 2 + γ ^ 2) • f.2 := by
    calc γ • x = α • (γ • f.1) + γ ^ 2 • f.2 := by rw [e1]; module
      _ = _ := by rw [← e2]; module
  refine ⟨(α ^ 2 + γ ^ 2)⁻¹ * (α' * α + γ' * γ), ?_⟩
  calc x' = (α ^ 2 + γ ^ 2)⁻¹ • (α' • ((α ^ 2 + γ ^ 2) • f.1) + γ' • ((α ^ 2 + γ ^ 2) • f.2)) := by
        rw [smul_comm α', smul_comm γ', ← smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, e1']
    _ = _ := by rw [← f1, ← f2]; module

/-- the vertices of a face of the orbit complex that lie on the first copy -/
noncomputable def cnt1 (T : Finset (AtomOf (XiVtx B))) : ℕ := by
  classical exact (T.filter fun A => ∀ v ∈ A.val, v.half = false).card

section Main
variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

theorem ray_eq (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) {v w : XiVtx B} (hv : {v} ∈ ΞΞ) (hw : {w} ∈ ΞΞ) (h : xiRay χ k v = xiRay χ k w) : v = w := by
  have h1 : xiRay χ k v ∈ ocone (xiRay χ k) {v} := ⟨fun _ => 1, fun _ _ => one_pos, by rw [Finset.sum_singleton, one_smul]⟩
  have h2 : xiRay χ k v ∈ ocone (xiRay χ k) {w} := ⟨fun _ => 1, fun _ _ => one_pos, by rw [Finset.sum_singleton, one_smul, h]⟩
  exact Finset.singleton_injective (carrier_uniq hF hv hw h1 h2)

include hM hω hk in
/-- the number of the extensions of `b` on the first copy is odd -/
theorem ext_odd {τ : XiVtx B → XiVtx B} {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {φ : ℝ} (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) (hτ : IsAntiMap cs χ ω k τ g φ)
    {S : Finset (AtomOf (XiVtx B))} (hS : S ∈ orbitS ΞΞ {τ}) (hc : Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) ≤ S.card + 1) :
    ((ext1 ΞΞ (fun v => τ (τ v)) XiVtx.half false (S.biUnion AtomOf.val)).card : ZMod 2) = 1 := by
  have hcx := fan_cx hF
  obtain ⟨hSa, hb⟩ := mem_orbitS.1 hS
  set b := S.biUnion AtomOf.val with hbdef
  have hbτ : b.image τ = b := inv_singleton.1 (union_inv hSa)
  set q : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) with hq
  have hqg : ∀ y, q y = g (g y) := fun _ => rfl
  have hθρ : ∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay χ k (τ (τ a)) = LinearMap.prodMap q q (xiRay χ k a) := fun c hc a ha => by
    rw [hτ.ray _ (hτ.face c hc) _ (Finset.mem_image_of_mem _ ha), hτ.ray c hc a ha, cL_sq]; rfl
  have hθΦ : ∀ c ∈ ΞΞ, c.image (fun v => τ (τ v)) ∈ ΞΞ := fun c hc => by
    have := hτ.face _ (hτ.face c hc)
    rwa [Finset.image_image] at this
  have hθh : ∀ v, (τ (τ v)).half = v.half := fun v => by rw [hτ.half, hτ.half]
  have hodd : ∀ G ∈ ΞΞ, G.image (fun v => τ (τ v)) = G → ((Finset.filter (fun H => H.image (fun v => τ (τ v)) = H ∧ G ⊆ H) ΞΞ).card : ZMod 2) = 1 := fun G hG h =>
    inv_odd' (r := xiRay χ k) (Φ := Xi cs χ ω k) (θ := fun v => τ (τ v)) (L := LinearMap.prodMap q q) hF hθρ hθΦ hG h
  -- the vector of `b`
  have hz := inv_sum (r := xiRay χ k) (hτ.ray b hb) hbτ
  obtain ⟨p₁, p₂, hp⟩ : ∃ p₁ p₂, ∑ v ∈ b, xiRay χ k v = (p₁, p₂) := ⟨_, _, rfl⟩
  rw [hp] at hz
  have hbz : (p₁, p₂) ∈ ocone (xiRay χ k) b := ⟨fun _ => 1, fun _ _ => one_pos, by rw [← hp]; exact Finset.sum_congr rfl fun v _ => (one_smul ℝ _).symm⟩
  have hz2 := cL_sq g φ (p₁, p₂)
  rw [hz, hz] at hz2
  have hq₁ : q p₁ = p₁ := (congrArg Prod.fst hz2).symm
  have hq₂ : q p₂ = p₂ := (congrArg Prod.snd hz2).symm
  obtain ⟨t, ht⟩ := ex_t cs p₁ p₂
  set p := p₁ + t • p₂ with hpdef
  have hst : ∀ w : W, ρ w p = p ↔ ρ w p₁ = p₁ ∧ ρ w p₂ = p₂ := fun w => ⟨ht w, fun h => by rw [hpdef, map_add, map_smul, h.1, h.2]⟩
  have hqp : q p = p := by rw [hpdef, map_add, map_smul, hq₁, hq₂]
  -- `g` normalises the stabiliser of `p`
  rw [cL_apply] at hz
  have e1 : Real.cos φ • g p₁ + Real.sin φ • g p₂ = p₁ := congrArg Prod.fst hz
  have e2 : Real.sin φ • g p₁ - Real.cos φ • g p₂ = p₂ := congrArg Prod.snd hz
  have hcs := Real.sin_sq_add_cos_sq φ
  have g1 : g p₁ = Real.cos φ • p₁ + Real.sin φ • p₂ := by
    calc g p₁ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) • g p₁ := by rw [hcs, one_smul]
      _ = Real.cos φ • (Real.cos φ • g p₁ + Real.sin φ • g p₂) + Real.sin φ • (Real.sin φ • g p₁ - Real.cos φ • g p₂) := by module
      _ = _ := by rw [e1, e2]
  have g2 : g p₂ = Real.sin φ • p₁ - Real.cos φ • p₂ := by
    calc g p₂ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) • g p₂ := by rw [hcs, one_smul]
      _ = Real.sin φ • (Real.cos φ • g p₁ + Real.sin φ • g p₂) - Real.cos φ • (Real.sin φ • g p₁ - Real.cos φ • g p₂) := by module
      _ = _ := by rw [e1, e2]
  have hgn : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, g (ρ w y) = ρ w' (g y) := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hst w).1 hw
    obtain ⟨w', h3⟩ := hτ.nor w
    have a1 := h3 p₁
    have a2 := h3 p₂
    rw [h1] at a1
    rw [h2] at a2
    refine ⟨w', (hst w').2 ⟨?_, ?_⟩, h3⟩
    · conv_lhs => rw [← e1]
      rw [map_add, map_smul, map_smul, ← a1, ← a2, e1]
    · conv_lhs => rw [← e2]
      rw [map_sub, map_smul, map_smul, ← a1, ← a2, e2]
  have hgn' : ∀ w : W, ρ w p = p → ∃ w' : W, ρ w' p = p ∧ ∀ y, ρ w (g y) = g (ρ w' y) := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hst w).1 hw
    obtain ⟨w', h3⟩ := hτ.nor' w
    refine ⟨w', (hst w').2 ⟨g.injective ?_, g.injective ?_⟩, h3⟩
    · rw [← h3, g1, map_add, map_smul, map_smul, h1, h2]
    · rw [← h3, g2, map_sub, map_smul, map_smul, h1, h2]
  -- the dimension bound
  have hfan := traceS hF {(τ, cL g φ)} (by rintro _ rfl; exact hτ.ray) (by rintro _ rfl; exact hτ.face)
  rw [Set.image_singleton, Set.image_singleton] at hfan
  have hli := hfan.2.2.1 S hS
  have hrk : S.card ≤ Module.finrank ℝ (FX cs (cL g φ) p) := by
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_coe] at h1
    rw [← h1]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨A, hA⟩, rfl⟩
    have hAb : A.val ⊆ b := Finset.subset_biUnion_of_mem AtomOf.val hA
    have hAΦ : A.val ∈ ΞΞ := hcx.2 _ hb _ hAb
    have hAτ : A.val.image τ = A.val := inv_singleton.1 (mem_atomsS.1 (atom_val (hSa hA))).2.2.1
    refine ⟨inv_sum (r := xiRay χ k) (hτ.ray _ hAΦ) hAτ, fun w hw => ?_⟩
    have h2 := (stab_carrier cs χ hM hω hk hF hb hbz w).2 ((hst w).1 hw)
    have h3 : ∀ v ∈ A.val, ρ w (xiRay χ k v).1 = (xiRay χ k v).1 ∧ ρ w (xiRay χ k v).2 = (xiRay χ k v).2 := fun v hv => by
      have h4 := act_ray (k := k) cs χ w v
      rw [h2 v (hAb hv)] at h4
      exact ⟨(congrArg Prod.fst h4).symm, (congrArg Prod.snd h4).symm⟩
    change ρ w (∑ v ∈ A.val, xiRay χ k v).1 = (∑ v ∈ A.val, xiRay χ k v).1 ∧ ρ w (∑ v ∈ A.val, xiRay χ k v).2 = (∑ v ∈ A.val, xiRay χ k v).2
    rw [Prod.fst_sum, Prod.snd_sum, map_sum, map_sum]
    exact ⟨Finset.sum_congr rfl fun v hv => (h3 v hv).1, Finset.sum_congr rfl fun v hv => (h3 v hv).2⟩
  have hN := N_le (φ := φ) cs hτ.iso hgn (by have := FN_le cs (cL g φ) p; omega)
  -- the count at the real vector `p`
  obtain ⟨b₀, hb₀, hbz₀⟩ := ex_carrier hF ((p, 0) : VV)
  rw [ext_path cs χ hM hω hk hF hθh hodd hθρ hθΦ hq₁ hq₂ hb hbz ht hb₀ hbz₀ false]
  have hκρ : ∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay χ k (xiT χ 1 a) = cj B (xiRay χ k a) := fun c hc a ha => by
    rw [F74.Equivar.xiRay_xiT cs χ ω k hk 1 c hc a ha]
    refine Prod.ext ?_ ?_
    · change ρ 1 (xiRay χ k a).1 = (xiRay χ k a).1; rw [map_one]; rfl
    · change -(ρ 1 (xiRay χ k a).2) = -(xiRay χ k a).2; rw [map_one]; rfl
  have hκΦ : ∀ c ∈ ΞΞ, c.image (xiT χ 1) ∈ ΞΞ := fun c hc => FANIND.xiT_mem ⟨B, M, W, cs, χ, hM⟩ hω k hk 1 hc
  have hbκ : b₀.image (xiT χ 1) = b₀ := carrier_inv (r := xiRay χ k) (Φ := Xi cs χ ω k) (θ := xiT χ 1) (L := cj B) hF hκρ hκΦ hb₀ hbz₀ (Prod.ext rfl neg_zero)
  have hreal := real_odd cs χ hM hω hk hF hθρ hθΦ hκρ hκΦ hqp (fun u v => by rw [hqg, hqg, hτ.iso, hτ.iso])
    (fun w hw => by
      obtain ⟨w₁, h1, h2⟩ := hgn' w hw
      obtain ⟨w₂, h3, h4⟩ := hgn' w₁ h1
      exact ⟨w₂, h3, fun v => by rw [hqg, hqg, h2, h4]⟩) hb₀ hbz₀ hN
    (fun v hv x hx hpx i hi hi' => colour_ok cs χ hv hτ.iso hgn hgn' hN hx hi hi')
  rw [← hreal]
  have hsing : ∀ {c v}, c ∈ ΞΞ → v ∈ c → {v} ∈ ΞΞ := fun hc hv => hcx.2 _ hc _ (Finset.singleton_subset_iff.2 hv)
  have hκκ : ∀ c ∈ ΞΞ, ∀ v ∈ c, xiT χ 1 (xiT χ 1 v) = v := fun c hc v hv => by
    refine ray_eq cs χ hF (hsing (hκΦ _ (hκΦ c hc)) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv))) (hsing hc hv) ?_
    rw [hκρ _ (hκΦ c hc) _ (Finset.mem_image_of_mem _ hv), hκρ c hc v hv]
    exact Prod.ext rfl (neg_neg _)
  have hκθ : ∀ c ∈ ΞΞ, ∀ v ∈ c, τ (τ (xiT χ 1 v)) = xiT χ 1 (τ (τ v)) := fun c hc v hv => by
    refine ray_eq cs χ hF (hsing (hθΦ _ (hκΦ c hc)) (Finset.mem_image_of_mem (fun v => τ (τ v)) (Finset.mem_image_of_mem _ hv)))
      (hsing (hκΦ _ (hθΦ c hc)) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem (fun v => τ (τ v)) hv))) ?_
    rw [hθρ _ (hκΦ c hc) _ (Finset.mem_image_of_mem _ hv), hκρ c hc v hv, hκρ _ (hθΦ c hc) _ (Finset.mem_image_of_mem (fun v => τ (τ v)) hv), hθρ c hc v hv]
    exact Prod.ext rfl (map_neg q _)
  have hinj : ∀ c ∈ ΞΞ, Set.InjOn (xiT χ 1) c := fun c hc x hx y hy h => by rw [← hκκ c hc x hx, h, hκκ c hc y hy]
  refine (inv_card _ (fun A : Finset (XiVtx B) => A.image (xiT χ 1)) ?_ ?_).symm
  · intro A hA
    obtain ⟨h1, h2, h3, h4, h5⟩ := Finset.mem_filter.1 hA
    refine Finset.mem_filter.2 ⟨hκΦ A h1, ?_, ?_, ?_, ?_⟩
    · rw [Finset.image_image]
      conv_rhs => rw [← h2, Finset.image_image]
      exact Finset.image_congr fun v hv => hκθ A h1 v hv
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact h3 u hu
    · rw [← hbκ, Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨u', hu', h6⟩ := Finset.mem_image.1 hv'
      have := hinj _ h5 (Finset.mem_coe.2 (Finset.mem_union_left _ hu')) (Finset.mem_coe.2 (Finset.mem_union_right _ hu)) h6
      exact Finset.disjoint_left.1 h4 hu (this ▸ hu')
    · have h6 := hκΦ _ h5
      rw [Finset.image_union, hbκ] at h6
      exact h6
  · intro A hA
    have h1 := (Finset.mem_filter.1 hA).1
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr fun v hv => hκκ A h1 v hv

/-- `A` is a vertex of the orbit complex on the first copy -/
def Wh (A : AtomOf (XiVtx B)) : Prop := ∀ v ∈ A.val, v.half = false

include hM hω hk in
/-- one half of the comparison at a wall -/
theorem wall_half {τ : XiVtx B → XiVtx B} {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {φ : ℝ} (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) (hτ : IsAntiMap cs χ ω k τ g φ)
    {S : Finset (AtomOf (XiVtx B))} {o₁ o₂ : AtomOf (XiVtx B)} (hS : S ∈ orbitS ΞΞ {τ}) (hc : S.card + 1 = Module.finrank ℝ (LinearMap.ker (cL g φ - 1)))
    (h₁ : insert o₁ S ∈ orbitS ΞΞ {τ}) (h₂ : insert o₂ S ∈ orbitS ΞΞ {τ}) (n₁ : o₁ ∉ S) (n₂ : o₂ ∉ S) (h₁₂ : o₁ ≠ o₂) (hw : Wh o₁) : Wh o₂ := by
  classical
  by_contra hw₂
  have hcx := fan_cx hF
  have hodd := ext_odd cs χ hM hω hk hF hτ hS (by omega)
  have hsph : IsHomologySphere (orbitS ΞΞ {τ}) ((Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1) := orbit_sphere hF hτ.ray hτ.face
  obtain ⟨hSa, hb⟩ := mem_orbitS.1 hS
  obtain ⟨h₁a, h₁b⟩ := mem_orbitS.1 h₁
  obtain ⟨h₂a, h₂b⟩ := mem_orbitS.1 h₂
  set b := S.biUnion AtomOf.val with hbdef
  have hbτ : b.image τ = b := inv_singleton.1 (union_inv hSa)
  rw [Finset.biUnion_insert, Finset.union_comm] at h₁b h₂b
  have m₁ : o₁.val ∈ atomsS ΞΞ {τ} := atom_val (h₁a (Finset.mem_insert_self _ _))
  have hdis : ∀ {o}, o ∉ S → o.val ∈ atomsS ΞΞ {τ} → Disjoint o.val b := by
    intro o ho hoa
    rw [Finset.disjoint_left]
    intro v hv hvb
    obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hvb
    have h3 := atomS_eq hcx hoa (atom_val (hSa hA)) hv hvA
    exact ho (by have : o = A := by cases o; cases A; exact congrArg AtomOf.mk h3
                 rw [this]; exact hA)
  have hinj : ∀ A, b ∪ A ∈ ΞΞ → A.image (fun v => τ (τ v)) = A → Set.InjOn τ (b ∪ A : Finset (XiVtx B)) := by
    intro A hA h x hx y hy hxy
    have h3 : (b ∪ A).image (fun v => τ (τ v)) = b ∪ A := by
      rw [Finset.image_union, h]
      congr 1
      conv_rhs => rw [← hbτ, ← hbτ, Finset.image_image]
      rfl
    have h4 : Set.InjOn (fun v => τ (τ v)) (b ∪ A : Finset (XiVtx B)) := Finset.card_image_iff.1 (by rw [h3])
    exact h4 hx hy (congrArg τ hxy)
  rw [← inv_card _ (fun A : Finset (XiVtx B) => A.image τ) (fun A hA => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := Finset.mem_filter.1 hA
      refine Finset.mem_filter.2 ⟨hτ.face A h1, ?_, ?_, ?_, ?_⟩
      · conv_rhs => rw [← h2]
        rw [Finset.image_image, Finset.image_image]; rfl
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        rw [hτ.half]; exact h3 u hu
      · rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        rw [← hbτ] at hv'
        obtain ⟨u', hu', h6⟩ := Finset.mem_image.1 hv'
        have := hinj A h5 h2 (Finset.mem_coe.2 (Finset.mem_union_left _ hu')) (Finset.mem_coe.2 (Finset.mem_union_right _ hu)) h6
        exact Finset.disjoint_left.1 h4 hu (this ▸ hu')
      · have h6 := hτ.face _ h5
        rw [Finset.image_union, hbτ] at h6
        exact h6) (fun A hA => by
      have h2 := (Finset.mem_filter.1 hA).2.1
      conv_rhs => rw [← h2]
      rw [Finset.image_image]; rfl)] at hodd
  have hfix : (ext1 ΞΞ (fun v => τ (τ v)) XiVtx.half false b).filter (fun A => A.image τ = A) = {∅, o₁.val} := by
    have hττ : ∀ A : Finset (XiVtx B), A.image τ = A → A.image (fun v => τ (τ v)) = A := fun A h => by
      conv_rhs => rw [← h, ← h, Finset.image_image]
      rfl
    ext A
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, hAτ⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := Finset.mem_filter.1 hA
      obtain ⟨S', hS', hU⟩ := exists_face (𝒯 := {τ}) hcx h5 (inv_singleton.2 (by rw [Finset.image_union, hbτ, hAτ]))
      have hSS : S ⊆ S' := orbit_sub hcx hS hS' (by rw [hU]; exact Finset.subset_union_left)
      obtain ⟨F, hFm, hSF, hFc⟩ := F1.Sphere.sphere_facet _ _ hsph S' hS'
      have h2F := wall_two hsph hS (by omega)
      have hF₁ : insert o₁ S ∈ (orbitS ΞΞ {τ}).filter (fun T => S ⊆ T ∧ (T.card : ℤ) = (Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1 + 1) :=
        Finset.mem_filter.2 ⟨h₁, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem n₁]; push_cast; omega⟩
      have hF₂ : insert o₂ S ∈ (orbitS ΞΞ {τ}).filter (fun T => S ⊆ T ∧ (T.card : ℤ) = (Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1 + 1) :=
        Finset.mem_filter.2 ⟨h₂, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem n₂]; push_cast; omega⟩
      have hne : insert o₁ S ≠ insert o₂ S := fun h => by
        have := h ▸ Finset.mem_insert_self o₁ S
        rcases Finset.mem_insert.1 this with h' | h'
        · exact h₁₂ h'
        · exact n₁ h'
      have hall : F = insert o₁ S ∨ F = insert o₂ S := by
        have h6 : ({insert o₁ S, insert o₂ S} : Finset (Finset (AtomOf (XiVtx B)))) = _ :=
          Finset.eq_of_subset_of_card_le (Finset.insert_subset hF₁ (Finset.singleton_subset_iff.2 hF₂)) (by rw [h2F, Finset.card_pair hne])
        have h7 : F ∈ ({insert o₁ S, insert o₂ S} : Finset (Finset (AtomOf (XiVtx B)))) := by
          rw [h6]; exact Finset.mem_filter.2 ⟨hFm, hSS.trans hSF, hFc⟩
        simpa using h7
      have hcase : ∀ o, o ∉ S → S' ⊆ insert o S → A = ∅ ∨ A = o.val := by
        intro o ho hle
        by_cases hoS : o ∈ S'
        · right
          have h6 : S' = insert o S := Finset.Subset.antisymm hle (Finset.insert_subset hoS hSS)
          have h7 : o.val ∪ b = b ∪ A := by rw [← hU, h6, Finset.biUnion_insert]
          have h8 := hdis ho (atom_val ((mem_orbitS.1 hS').1 hoS))
          ext v
          constructor
          · intro hv
            have : v ∈ o.val ∪ b := by rw [h7]; exact Finset.mem_union_right _ hv
            exact (Finset.mem_union.1 this).resolve_right (Finset.disjoint_left.1 h4 hv)
          · intro hv
            have : v ∈ b ∪ A := by rw [← h7]; exact Finset.mem_union_left _ hv
            exact (Finset.mem_union.1 this).resolve_left (Finset.disjoint_left.1 h8 hv)
        · left
          have h6 : S' = S := Finset.Subset.antisymm (fun x hx => (Finset.mem_insert.1 (hle hx)).resolve_left fun h => hoS (h ▸ hx)) hSS
          rw [h6] at hU
          refine Finset.eq_empty_of_forall_notMem fun v hv => Finset.disjoint_left.1 h4 hv ?_
          rw [hbdef, hU]; exact Finset.mem_union_right _ hv
      rcases hall with h | h
      · exact hcase o₁ n₁ (h ▸ hSF)
      · rcases hcase o₂ n₂ (h ▸ hSF) with h' | h'
        · exact Or.inl h'
        · exact absurd (fun v hv => h3 v (h' ▸ hv)) hw₂
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_filter.2 ⟨hcx.1, by simp, by simp, by simp, by simpa using hb⟩, by simp⟩
      · have hi := inv_singleton.1 (mem_atomsS.1 m₁).2.2.1
        exact ⟨Finset.mem_filter.2 ⟨(mem_atomsS.1 m₁).1, hττ _ hi, hw, hdis n₁ m₁, h₁b⟩, hi⟩
  rw [hfix, Finset.card_pair (Finset.nonempty_iff_ne_empty.1 (mem_atomsS.1 m₁).2.1).symm] at hodd
  exact absurd hodd (by decide)

include hM hω hk in
/-- all facets of the orbit complex have the same number of vertices on the first copy. -/
theorem sentenceB {τ : XiVtx B → XiVtx B} {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {φ : ℝ} (hF : IsCompleteFan ⊤ (xiRay χ k) ΞΞ) (hτ : IsAntiMap cs χ ω k τ g φ) :
    ∀ F ∈ facets (orbitS ΞΞ {τ}), ∀ G ∈ facets (orbitS ΞΞ {τ}), cnt1 F = cnt1 G := by
  classical
  have hsph : IsHomologySphere (orbitS ΞΞ {τ}) ((Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1) := orbit_sphere hF hτ.ray hτ.face
  refine chain_const (sphere_cm hsph) cnt1 fun F hF' G hG' h1 h2 => ?_
  have hcard : ∀ T ∈ facets (orbitS ΞΞ {τ}), (T.card : ℤ) = (Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1 + 1 := fun T hT =>
    F1.Sphere.card_maximal _ _ hsph T (mem_fc.1 hT).1 fun u hu h => ((mem_fc.1 hT).2 u hu h).symm
  have hsplit : ∀ {T S : Finset (AtomOf (XiVtx B))}, S ⊆ T → S.card + 1 = T.card → ∃ o, o ∉ S ∧ T = insert o S := by
    intro T S hs hc
    obtain ⟨o, ho⟩ := Finset.card_eq_one.1 (show (T \ S).card = 1 by have := Finset.card_sdiff_add_card_eq_card hs; omega)
    refine ⟨o, (Finset.mem_sdiff.1 (ho ▸ Finset.mem_singleton_self o : o ∈ T \ S)).2, ?_⟩
    rw [← Finset.sdiff_union_of_subset hs, ho]; rfl
  obtain ⟨o₁, n₁, e₁⟩ := hsplit (S := F ∩ G) Finset.inter_subset_left h1
  obtain ⟨o₂, n₂, e₂⟩ := hsplit (S := F ∩ G) Finset.inter_subset_right h2
  have hS : F ∩ G ∈ orbitS ΞΞ {τ} := hsph.1.2 F (mem_fc.1 hF').1 _ Finset.inter_subset_left
  have hc : (F ∩ G).card + 1 = Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) := by have := hcard F hF'; omega
  have h₁ : insert o₁ (F ∩ G) ∈ orbitS ΞΞ {τ} := e₁ ▸ (mem_fc.1 hF').1
  have h₂ : insert o₂ (F ∩ G) ∈ orbitS ΞΞ {τ} := e₂ ▸ (mem_fc.1 hG').1
  have h₁₂ : o₁ ≠ o₂ := fun h => n₁ (Finset.mem_inter.2 ⟨by rw [e₁]; exact Finset.mem_insert_self _ _, by rw [e₂, h]; exact Finset.mem_insert_self _ _⟩)
  have hiff : Wh o₁ ↔ Wh o₂ := ⟨wall_half cs χ hM hω hk hF hτ hS hc h₁ h₂ n₁ n₂ h₁₂, wall_half cs χ hM hω hk hF hτ hS hc h₂ h₁ n₂ n₁ h₁₂.symm⟩
  have hcnt : ∀ {o : AtomOf (XiVtx B)} {S : Finset (AtomOf (XiVtx B))}, o ∉ S → cnt1 (insert o S) = cnt1 S + if Wh o then 1 else 0 := by
    intro o S ho
    unfold cnt1
    rw [Finset.filter_insert]
    split_ifs with h h' h'
    · rw [Finset.card_insert_of_notMem fun h => ho (Finset.mem_filter.1 h).1]
    · exact absurd h h'
    · exact absurd h' h
    · rfl
  have k₁ := hcnt n₁
  have k₂ := hcnt n₂
  rw [← e₁] at k₁
  rw [← e₂] at k₂
  rw [k₁, k₂]
  simp only [hiff]

end Main
end Wall
end SGX

/-! ### Part SXF -/

namespace SGX
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANPAIRS L90SPH
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- a map of the labels that moves the time by `e` and the weight vectors by `s0 D` -/
structure ShiftData (e : ℤ) (lam : (B →₀ ℝ) → (B →₀ ℝ)) (w : (B →₀ ℝ) → ℤ) (D : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (s0 : W) : Prop where
  mem : ∀ a ∈ aPos cs, lam a ∈ aPos cs
  inj : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, lam a = lam b → a = b
  lev : ∀ a ∈ aPos cs, (levIdx χ (lam a) : ℤ) + w a * ((χ.order : ℤ) + 2) = levIdx χ a + e
  vec : ∀ a ∈ aPos cs, lft χ (w a) (xv χ (lam a)) = ρ s0 (D (xv χ a))
  com : ∀ v, ρ s0 (D (gam χ v)) = gam χ (ρ s0 (D v))
  conj : ∀ g : W, ∃ g' : W, ∀ v, D (ρ g v) = ρ g' (D v)
  cmp : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → Compat χ a b → Compat χ (lam a) (lam b)

/-- the vertex map of a shift -/
noncomputable def shV (lam : (B →₀ ℝ) → (B →₀ ℝ)) (w : (B →₀ ℝ) → ℤ) (D : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (v : CPFVtx B) : CPFVtx B :=
  ⟨lam v.root, ((-1 : ℝ) ^ (w v.root)) • D v.pt⟩

/-- the vertex map of a shift on the doubled complex -/
noncomputable def shX (lam : (B →₀ ℝ) → (B →₀ ℝ)) (w : (B →₀ ℝ) → ℤ) (D : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (v : XiVtx B) : XiVtx B := ⟨v.half, shV lam w D v.vtx⟩

variable {e : ℤ} {lam : (B →₀ ℝ) → (B →₀ ℝ)} {w : (B →₀ ℝ) → ℤ} {D : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} {s0 : W} (hS : ShiftData cs χ e lam w D s0)

theorem smul_neg1 (m : ℤ) (v : B →₀ ℝ) : ((-1 : ℝ) ^ m) • ((-1 : ℝ) ^ m) • v = v := by
  rw [neg1_mul, (even_add_self m).neg_one_zpow, one_smul]

include hS in
theorem ShiftData.lftc (m : ℤ) (v : B →₀ ℝ) : ρ s0 (D (lft χ m v)) = lft χ m (ρ s0 (D v)) := by
  have step : ∀ m : ℤ, ∀ v, ρ s0 (D (lft χ (m + 1) v)) = -gam χ (ρ s0 (D (lft χ m v))) := by
    intro m v
    rw [lft_next, map_neg, map_neg, hS.com]
  induction m using Int.induction_on with
  | zero => rw [lft_zero, lft_zero]
  | succ n ih => rw [step, ih, lft_next]
  | pred n ih =>
    have h1 := step (-(n : ℤ) - 1) v
    rw [sub_add_cancel, ih] at h1
    have h2 := lft_next cs χ (-(n : ℤ) - 1) (ρ s0 (D v))
    rw [sub_add_cancel] at h2
    rw [h2] at h1
    have h3 := neg_injective h1
    unfold gam at h3
    exact ((F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)).injective_iff_surjective.2 (fun y => ⟨ρ (χ.prod true * χ.prod false)⁻¹ y, rinv' cs _ y⟩) h3).symm

include hS in
theorem ShiftData.vecm {a : B →₀ ℝ} (ha : a ∈ aPos cs) (m : ℤ) : lft χ (m + w a) (xv χ (lam a)) = ρ s0 (D (lft χ m (xv χ a))) := by
  rw [FANTWO.lft_add, hS.vec a ha, hS.lftc]

include hS in
theorem ShiftData.pt {a : B →₀ ℝ} (ha : a ∈ aPos cs) {g g' : W} (hg : ∀ v, D (ρ g v) = ρ g' (D v)) :
    D (ρ g (xv χ a)) = ρ (g' * s0⁻¹) (lft χ (w a) (xv χ (lam a))) := by
  rw [hg, rmul, hS.vec a ha, rinv]

include hM hS in
theorem ShiftData.facet {p : Finset (CPFVtx B)} (hp : p ∈ facets (cpf cs χ)) : p.image (shV lam w D) ∈ facets (cpf cs χ) := by
  classical
  obtain ⟨a, g, ha, hA⟩ := (facet_iff cs χ hM 0 _).1 hp
  rw [vset_zero cs χ hM ha] at hA
  obtain ⟨g', hg'⟩ := hS.conj g
  have hmem : ∀ i, a i ∈ aPos cs := fun i => FANCHAR.mem_ap cs χ ha i
  have hinj : Function.Injective fun i => lam (a i) := fun i j h => ha.1 (hS.inj _ (hmem i) _ (hmem j) h)
  have hL : Lists χ (fun i => lam (a i)) := by
    refine ⟨hinj, ?_⟩
    have h1 : Finset.univ.image (fun i => lam (a i)) ∈ gammaC χ := by
      have h2 := (F44.Bridge.mem_gammaC_iff χ _).1 ha.2.1
      refine (F44.Bridge.mem_gammaC_iff χ _).2 ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hS.mem _ (hmem i)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        have hij : a i ≠ a j := fun h => hxy (by rw [h])
        exact hS.cmp _ (hmem i) _ (hmem j) hij (h2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij)
    refine ⟨h1, fun E hE hsub => Finset.eq_of_subset_of_card_le hsub ?_⟩
    obtain ⟨-, g1, hg1, hEg, hgc⟩ := F60.gamma_pure cs χ E hE
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact (Finset.card_le_card hEg).trans hgc.le
  have hkey : ∀ i, shV lam w D ⟨a i, ρ g (xv χ (a i))⟩ = cls (lam (a i)) (w (a i)) (ρ (g' * s0⁻¹) (lft χ (w (a i)) (xv χ (lam (a i))))) := fun i => by
    unfold shV cls; dsimp only; rw [hS.pt cs χ (hmem i) hg']
  have htime : ∀ i, time χ (lam (a i)) (w (a i)) = levIdx χ (a i) + e := fun i => hS.lev _ (hmem i)
  have hlr := lev_range cs χ hM ha
  refine (facet_iff cs χ hM e _).2 ⟨_, g' * s0⁻¹, hL, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have hx' : x ∈ (p : Set (CPFVtx B)) := hx
    rw [hA] at hx'
    obtain ⟨i, rfl⟩ := hx'
    exact ⟨i, w (a i), by rw [htime]; linarith [(hlr i).1], by rw [htime]; linarith [(hlr i).2], hkey i⟩
  · rintro ⟨i, m, h1, h2, rfl⟩
    have : m = w (a i) := time_inj cs χ h1 h2 (by rw [htime]; linarith [(hlr i).1]) (by rw [htime]; linarith [(hlr i).2])
    rw [this, ← hkey]
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ ?_)
    have : (⟨a i, ρ g (xv χ (a i))⟩ : CPFVtx B) ∈ (p : Set (CPFVtx B)) := by rw [hA]; exact ⟨i, rfl⟩
    exact this

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hS hω hk in
theorem ShiftData.adj {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) {g₁ g₂ : W} (h : mixedAdj cs χ ω k ⟨a, ρ g₁ (xv χ a)⟩ ⟨b, ρ g₂ (xv χ b)⟩) :
    mixedAdj cs χ ω k (shV lam w D ⟨a, ρ g₁ (xv χ a)⟩) (shV lam w D ⟨b, ρ g₂ (xv χ b)⟩) := by
  obtain ⟨⟨n, hn1, hn2⟩⟩ : Nonempty {n : ℤ // -1 ≤ FANLINK.time χ b n - FANLINK.time χ a 0 ∧ FANLINK.time χ b n - FANLINK.time χ a 0 ≤ χ.order + 1} := by
    obtain ⟨n, hn⟩ := (FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk a ha b hb).1 0
    exact ⟨⟨n, hn⟩⟩
  obtain ⟨g, h1, h2⟩ := ((FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk a ha b hb).2 _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ 0 n hn1 hn2).1 h
  change ρ g (lft χ 0 _) = _ at h1
  change ρ g (lft χ n _) = _ at h2
  obtain ⟨g', hg'⟩ := hS.conj g
  obtain ⟨g₁', hg₁'⟩ := hS.conj g₁
  obtain ⟨g₂', hg₂'⟩ := hS.conj g₂
  have orb : ∀ (c : B →₀ ℝ) (hc : c ∈ aPos cs) (u u' : W) (hu : ∀ v, D (ρ u v) = ρ u' (D v)), ∃ q : W, ((-1 : ℝ) ^ (w c)) • D (ρ u (xv χ c)) = ρ q (xv χ (lam c)) := by
    intro c hc u u' hu
    refine ⟨u' * s0⁻¹ * (χ.prod true * χ.prod false) ^ (w c), ?_⟩
    rw [hS.pt cs χ hc hu]
    unfold lft
    rw [map_smul, smul_neg1, ← rmul]
  have hta : FANLINK.time χ (lam a) (w a) = FANLINK.time χ a 0 + e := by
    have := hS.lev a ha; unfold FANLINK.time; linarith
  have htb : FANLINK.time χ (lam b) (n + w b) = FANLINK.time χ b n + e := by
    have := hS.lev b hb; unfold FANLINK.time; linarith
  refine ((FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk (lam a) (hS.mem a ha) (lam b) (hS.mem b hb)).2 _ _ (orb a ha g₁ g₁' hg₁') (orb b hb g₂ g₂' hg₂')
    (w a) (n + w b) (by rw [hta, htb]; linarith) (by rw [hta, htb]; linarith)).2 ⟨g' * s0⁻¹, ?_, ?_⟩
  · change ρ _ (lft χ _ _) = _
    have := hS.vecm cs χ ha 0
    rw [zero_add] at this
    rw [this, rmul, rinv, ← hg', h1, zpow_zero, one_smul, smul_neg1]
  · change ρ _ (lft χ _ _) = _
    rw [hS.vecm cs χ hb n, rmul, rinv, ← hg', h2, map_smul, zpow_add₀ (by norm_num), ← smul_smul, smul_neg1]

include hM hS hω hk in
/-- a shift maps faces of the doubled complex to faces -/
theorem ShiftData.Xi_mem {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : c.image (shX lam w D) ∈ Xi cs χ ω k := by
  classical
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp1
  refine Finset.mem_biUnion.2 ⟨(p.1.image (shV lam w D)).image (XiVtx.mk false) ∪ (p.2.image (shV lam w D)).image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(p.1.image (shV lam w D), p.2.image (shV lam w D)), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hS.facet cs χ hM h1, hS.facet cs χ hM h2⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv'
    have h3 := hp2 x hx y hy
    obtain ⟨C, hC, u, hu⟩ := (F74.Act.mem_facets_cpf_iff cs χ _).1 h1
    obtain ⟨C', hC', u', hu'⟩ := (F74.Act.mem_facets_cpf_iff cs χ _).1 h2
    rw [hu] at hx; rw [hu'] at hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have hap : ∀ {C : Finset (B →₀ ℝ)}, IsCluster χ C → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => ((F44.Bridge.mem_gammaC_iff χ _).1 hC.1).1 ha
    exact hS.adj cs χ hM hω hk (hap hC a ha) (hap hC' b hb) h3
  · refine Finset.mem_powerset.2 ((Finset.image_subset_image (Finset.mem_powerset.1 hcf)).trans ?_)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))

theorem rot_phv' (h : ℕ) (n e : ℤ) (y : B →₀ ℝ) : ROTCM.rotL B (Real.pi * (e : ℝ) / ((h : ℝ) + 2)) (ROTCM.phv h n y) = ROTCM.phv h (n + e) y := by
  have key : Real.pi * (((n + e : ℤ)) : ℝ) / ((h : ℝ) + 2) = Real.pi * (e : ℝ) / ((h : ℝ) + 2) + Real.pi * (n : ℝ) / ((h : ℝ) + 2) := by
    push_cast; ring
  simp only [ROTCM.rotL_apply, ROTCM.phv, key, Real.cos_add, Real.sin_add, smul_smul, ← sub_smul, ← add_smul]

theorem phv_sgn (h : ℕ) (n m : ℤ) (y : B →₀ ℝ) : ROTCM.phv h (n + m * ((h : ℤ) + 2)) (((-1 : ℝ) ^ m) • y) = ROTCM.phv h n y := by
  induction m using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [← ih, ← ROTCM.phv_half h (n + (j : ℤ) * ((h : ℤ) + 2))]
    congr 1
    · push_cast; ring
    · rw [zpow_add₀ (by norm_num), zpow_one, mul_neg_one, neg_smul]
  | pred j ih =>
    rw [← ih, ← ROTCM.phv_half h (n + (-(j : ℤ) - 1) * ((h : ℤ) + 2))]
    congr 1
    · push_cast; ring
    · rw [show (-(j : ℤ)) = (-(j : ℤ) - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_one, mul_neg_one, neg_smul]; simp

include hM hS hk in
/-- a shift on the rays -/
theorem ShiftData.ray {v : XiVtx B} (hv : v.vtx.root ∈ aPos cs) :
    xiRay χ k (shX lam w D v) = ROTCM.rotL B (Real.pi * (e : ℝ) / ((χ.order : ℝ) + 2)) (LinearMap.prodMap D D (xiRay χ k v)) := by
  obtain ⟨b, a, y⟩ := v
  have hk1 : ∀ a ∈ aPos cs, k a = (levIdx χ a : ZMod (2 * (χ.order + 2))) := fun a ha => HXT41.eq_kDec_of_isDecoration cs hM χ hk a ha
  have hP : ∀ (n : ℤ) (y : B →₀ ℝ), LinearMap.prodMap D D (ROTCM.phv χ.order n y) = ROTCM.phv χ.order n (D y) := fun n y => by
    simp [ROTCM.phv, LinearMap.prodMap_apply]
  have hval : ∀ a ∈ aPos cs, ∀ (y : B →₀ ℝ) (b : Bool), xiRay χ k ⟨b, ⟨a, y⟩⟩ = ROTCM.phv χ.order ((levIdx χ a : ℤ) + if b then 1 else 0) y := by
    intro a ha y b
    rw [ROTCM.ray_phv]
    refine ROTCM.phv_congr ?_ y
    push_cast
    rw [ZMod.natCast_zmod_val, hk1 a ha]
  unfold shX shV
  dsimp only at hv ⊢
  rw [hval _ (hS.mem a hv), hval a hv, hP, rot_phv', ← phv_sgn χ.order _ (-(w a)) (D y), show ((-1 : ℝ) ^ (-(w a))) = (-1 : ℝ) ^ (w a) by rw [zpow_neg, ← inv_zpow, inv_neg_one]]
  congr 1
  have := hS.lev a hv
  linarith

end
end SGX

/-! ### Part SXG -/

namespace SGX
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANPAIRS L90SPH
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  (d : Equiv.Perm B) (hdM : ∀ i j, M (d i) (d j) = M i j)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the linear map with `α_i ↦ α_{d i}` -/
noncomputable def dg (d : Equiv.Perm B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ d

theorem dg_apply (v : B →₀ ℝ) : dg d v = Finsupp.mapDomain d v := rfl

theorem dg_simple (i : B) : dg d (simpleRoot i) = simpleRoot (d i) := F59.OppAux.mapDomain_simpleRoot d i

theorem dg_neg (i : B) : dg d (-simpleRoot i) = -simpleRoot (d i) := by rw [map_neg, dg_simple]

theorem dg_inj : Function.Injective (dg d) := Finsupp.mapDomain_injective d.injective

theorem dg_eq_neg {a : B →₀ ℝ} {i : B} (h : dg d a = -simpleRoot (d i)) : a = -simpleRoot i := dg_inj d (h.trans (dg_neg d i).symm)

include hdM in
theorem dg_mem {a : B →₀ ℝ} (ha : a ∈ aPos cs) : dg d a ∈ aPos cs := F49.BaseApi.mapDomain_mem_aPos cs cs d (fun k l => (hdM k l).symm) a ha

include hdM in
theorem dg_conj (g : W) : ∃ g' : W, ∀ v, dg d (ρ g v) = ρ g' (dg d v) := by
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs cs d (fun k l => (hdM k l).symm)
  refine ⟨φ g, ?_⟩
  induction g using cs.simple_induction_left with
  | one => intro v; rw [map_one, map_one, map_one]; rfl
  | mul_simple_left g i ih =>
    intro v
    rw [map_mul φ, rmul, rmul, ← ih, hφ, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, dg_simple]
    congr 3
    exact (F49.BaseApi.form_mapDomain d (fun k l => (hdM k l).symm) i (ρ g v)).symm

theorem van (χ' : Bicolouring cs) (b : Bool) : F59.OppAux.EmbVan χ' d b := fun l hl => absurd (d.apply_symm_apply l) (hl _)

section keep
variable (hc : ∀ i, χ.colour (d i) = χ.colour i)

include hdM hc in
theorem emb0 : F59.OppAux.IsEmb χ χ d := ⟨d.injective, fun k l => (hdM k l).symm, fun k => (hc k).symm⟩

include hdM hc in
theorem lev0 (p : ℕ) {a : B →₀ ℝ} (ha : a ∈ lev χ p) : dg d a ∈ lev χ p := by
  have hR := (emb0 cs χ d hdM hc).riter_eq (van cs d χ) (p / 2)
  unfold lev at ha ⊢
  split_ifs at ha ⊢ with h
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    exact ⟨-simpleRoot (d j), ⟨d j, (hc j).trans hj, rfl⟩, by rw [dg_apply, ← hR, ← dg_apply, dg_neg]⟩
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    exact ⟨simpleRoot (d j), ⟨d j, (hc j).trans hj, rfl⟩, by rw [dg_apply, ← hR, ← dg_apply, dg_simple]⟩

include hM hdM hc in
/-- the shift data of a diagram automorphism that keeps the colours -/
theorem shift0 : ShiftData cs χ 0 (dg d) (fun _ => 0) (dg d) 1 where
  mem a ha := dg_mem cs d hdM ha
  inj a _ b _ h := dg_inj d h
  lev a ha := by
    obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ ha
    rw [F79.Base.levEq cs hM χ h1 (lev0 cs χ d hdM hc _ h2)]; ring
  vec a ha := by
    rw [lft_zero, map_one]
    exact (emb0 cs χ d hdM hc).xv_eq (van cs d χ) a
  com v := by
    unfold gam
    rw [map_one]
    change dg d _ = ρ _ (dg d v)
    rw [rmul, rmul, dg_apply, dg_apply, (emb0 cs χ d hdM hc).prod_apply _ (van cs d χ _), (emb0 cs χ d hdM hc).prod_apply _ (van cs d χ _)]
  conj := dg_conj cs d hdM
  cmp a _ b _ _ h := (emb0 cs χ d hdM hc).compat_lift (van cs d χ) h

end keep

section swap

/-- the other colouring -/
def sw (χ : Bicolouring cs) : Bicolouring cs := ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (Bool.not_inj h)⟩

theorem sw_prod (b : Bool) (v : B →₀ ℝ) : ρ ((sw cs χ).prod b) v = ρ (χ.prod (!b)) v := by
  rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (!χ.colour i) = b ↔ _
  cases χ.colour i <;> cases b <;> simp

variable (hc : ∀ i, χ.colour (d i) = !χ.colour i)

include hdM hc in
theorem emb1 : F59.OppAux.IsEmb χ (sw cs χ) d := ⟨d.injective, fun k l => (hdM k l).symm, fun k => (hc k).symm⟩

include hdM hc in
theorem dg_prod (b : Bool) (v : B →₀ ℝ) : ρ (χ.prod b) (dg d v) = dg d (ρ (χ.prod (!b)) v) := by
  rw [← sw_prod]
  exact (emb1 cs χ d hdM hc).prod_apply b (van cs d χ b) v

theorem tau2 {a : B →₀ ℝ} (e : Bool) (ha : a ∈ aPos cs) : F49.tauC χ e (F49.tauC χ e a) = a := F59.OppAux.tauC_tauC cs χ e ha

theorem swap_tau (e : Bool) (a : B →₀ ℝ) : F49.tauC (sw cs χ) e a = F49.tauC χ (!e) a := by
  unfold F49.tauC
  rw [sw_prod]
  have : (∃ i, (sw cs χ).colour i ≠ e ∧ a = -simpleRoot i) ↔ ∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i := by
    refine exists_congr fun i => and_congr_left fun _ => ?_
    change (!χ.colour i) ≠ e ↔ _
    cases χ.colour i <;> cases e <;> simp
  by_cases h : ∃ i, (sw cs χ).colour i ≠ e ∧ a = -simpleRoot i
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

include hdM hc in
theorem tau_dg (e : Bool) (a : B →₀ ℝ) : F49.tauC χ e (dg d a) = dg d (F49.tauC χ (!e) a) := by
  rw [← swap_tau cs χ]
  exact (emb1 cs χ d hdM hc).tauC e (van cs d χ e) a

/-- the map of the labels in the case of two exchanged colours -/
noncomputable def lam1 (d : Equiv.Perm B) (a : B →₀ ℝ) : B →₀ ℝ := F49.tauC χ true (dg d a)

include hdM in
theorem lam1_mem {a : B →₀ ℝ} (ha : a ∈ aPos cs) : lam1 cs χ d a ∈ aPos cs := F59.OppAux.tauC_mem cs χ true (dg_mem cs d hdM ha)

include hdM hc in
theorem lam1_R {a : B →₀ ℝ} (ha : a ∈ aPos cs) : lam1 cs χ d (Rphi χ a) = Rphi χ (lam1 cs χ d a) := by
  unfold lam1
  rw [F59.OppAux.Rphi_eq_tauC, F59.OppAux.Rphi_eq_tauC, tau_dg cs χ d hdM hc, tau_dg cs χ d hdM hc, tau_dg cs χ d hdM hc, tau_dg cs χ d hdM hc]
  simp only [Bool.not_true, Bool.not_false]

include hdM hc in
theorem lam1_iter {a : B →₀ ℝ} (ha : a ∈ aPos cs) (n : ℕ) : lam1 cs χ d ((Rphi χ)^[n] a) = (Rphi χ)^[n] (lam1 cs χ d a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lam1_R cs χ d hdM hc (F59.OppAux.Riter_mem cs χ ha n), ih]

include hc in
theorem lam1_white {i : B} (hi : χ.colour i = false) : lam1 cs χ d (-simpleRoot i) = simpleRoot (d i) := by
  unfold lam1
  rw [dg_neg]
  unfold F49.tauC
  rw [if_neg, map_neg]
  · rw [F59.OppAux.prod_simpleRoot_same χ (by rw [hc, hi]; rfl), neg_neg]
  · rintro ⟨j, hj, h⟩
    have := F59.OppAux.simpleRoot_inj (neg_injective h)
    rw [← this, hc, hi] at hj; exact hj rfl

include hc in
theorem lam1_black {j : B} (hj : χ.colour j = true) : lam1 cs χ d (simpleRoot j) = Rphi χ (-simpleRoot (d j)) := by
  have hdj : χ.colour (d j) = false := by rw [hc, hj]; rfl
  have hn : ∀ i l : B, (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot l := fun i l h => by
    have h1 := congrArg (fun v : B →₀ ℝ => v i) h
    simp only [Finsupp.neg_apply] at h1
    have h2 : (simpleRoot i : B →₀ ℝ) i = 1 := by simp [simpleRoot]
    have h3 : 0 ≤ (simpleRoot l : B →₀ ℝ) i := F59.OppAux.simple_nonneg l i
    linarith
  unfold lam1
  rw [dg_simple, F59.OppAux.Rphi_eq_tauC]
  have h1 : F49.tauC χ false (-simpleRoot (d j)) = simpleRoot (d j) := by
    unfold F49.tauC
    rw [if_neg, map_neg, F59.OppAux.prod_simpleRoot_same χ hdj, neg_neg]
    rintro ⟨l, hl, h⟩
    rw [← F59.OppAux.simpleRoot_inj (neg_injective h)] at hl; exact hl hdj
  rw [h1]

include hM in
theorem lev_iter {a : B →₀ ℝ} {p : ℕ} (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p) (n : ℕ) : (Rphi χ)^[n] a ∈ lev χ ((p + 2 * n) % (χ.order + 2)) := by
  have hL := F44.OptApi.levelsL1_at cs hM χ
  induction n with
  | zero => rw [mul_zero, add_zero, Nat.mod_eq_of_lt (by omega)]; exact ha
  | succ n ih =>
    have h1 := hL.2.2 ((p + 2 * n) % (χ.order + 2)) (by have := Nat.mod_lt (p + 2 * n) (show 0 < χ.order + 2 by omega); omega)
    rw [Function.iterate_succ_apply', show (p + 2 * (n + 1)) % (χ.order + 2) = ((p + 2 * n) % (χ.order + 2) + 2) % (χ.order + 2) by rw [Nat.mod_add_mod]; ring_nf, ← h1]
    exact ⟨_, ih, rfl⟩

include hM hdM hc in
theorem lev1 {p : ℕ} (hp : p ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ p) : lam1 cs χ d a ∈ lev χ ((p + 1) % (χ.order + 2)) := by
  have h0 : ∀ i, χ.colour i = false → -simpleRoot i ∈ lev χ 0 := fun i hi => ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have h1 : ∀ i, χ.colour i = true → simpleRoot i ∈ lev χ 1 := fun i hi => ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  unfold lev at ha
  split_ifs at ha with h
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    rw [lam1_iter cs χ d hdM hc (F59.OppAux.neg_simple_mem_aPos cs j), lam1_white cs χ d hc hj]
    have := lev_iter cs χ hM (by omega) (h1 (d j) (by rw [hc, hj]; rfl)) (p / 2)
    rwa [show 1 + 2 * (p / 2) = p + 1 by omega] at this
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    rw [lam1_iter cs χ d hdM hc (F59.OppAux.simple_mem_aPos cs j), lam1_black cs χ d hc hj, ← Function.iterate_succ_apply]
    have := lev_iter cs χ hM (by omega) (h0 (d j) (by rw [hc, hj]; rfl)) (p / 2 + 1)
    rwa [show 0 + 2 * (p / 2 + 1) = p + 1 by omega] at this

open Classical in
/-- the number of the lift: `1` at the top level, `0` below -/
noncomputable def w1 (a : B →₀ ℝ) : ℤ := if ∃ i, χ.colour i = true ∧ a = -simpleRoot i then 1 else 0

include hdM hc in
theorem com1 (v : B →₀ ℝ) : ρ (χ.prod true) (dg d (gam χ v)) = gam χ (ρ (χ.prod true) (dg d v)) := by
  unfold gam
  rw [rmul, rmul, dg_prod cs χ d hdM hc, dg_prod cs χ d hdM hc, dg_prod cs χ d hdM hc, dg_prod cs χ d hdM hc]
  simp only [Bool.not_true, Bool.not_false]

include hM hdM hc in
/-- the shift data of a diagram automorphism that exchanges the colours -/
theorem shift1 : ShiftData cs χ 1 (lam1 cs χ d) (w1 cs χ) (dg d) (χ.prod true) where
  mem a ha := lam1_mem cs χ d hdM ha
  inj a ha b hb h := by
    unfold lam1 at h
    have := congrArg (F49.tauC χ true) h
    rw [tau2 cs χ true (dg_mem cs d hdM ha), tau2 cs χ true (dg_mem cs d hdM hb)] at this
    exact dg_inj d this
  lev a ha := by
    obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ ha
    have h3 := F79.Base.levEq cs hM χ (by have := Nat.mod_lt (levIdx χ a + 1) (show 0 < χ.order + 2 by omega); omega) (lev1 cs χ hM d hdM hc h1 h2)
    have htop := (F44.top_levels cs χ (F44.OptApi.levelsL1_at cs hM χ)).2
    rw [h3]
    unfold w1
    by_cases h : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [if_pos h]
      have : levIdx χ a = χ.order + 1 := F79.Base.levEq cs hM χ le_rfl (by rw [htop]; exact h)
      rw [this, show χ.order + 1 + 1 = χ.order + 2 by ring, Nat.mod_self]; push_cast; ring
    · rw [if_neg h]
      have : levIdx χ a ≠ χ.order + 1 := fun h' => h (by rw [h', htop] at h2; exact h2)
      rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
  vec a ha := by
    have hsub := F44.Bridge.xv_sub cs χ a
    unfold w1
    by_cases h : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [if_pos h]
      obtain ⟨i, hi, rfl⟩ := h
      have hdi : χ.colour (d i) = false := by rw [hc, hi]; rfl
      have h1 : lam1 cs χ d (-simpleRoot i) = -simpleRoot (d i) := by
        unfold lam1 F49.tauC
        rw [dg_neg, if_pos ⟨d i, by rw [hdi]; decide, rfl⟩]
      have h2 : xv χ (lam1 cs χ d (-simpleRoot i)) = -ρ (χ.prod false) (dg d (xv χ (-simpleRoot i))) := by
        rw [h1, F44.Bridge.xv_eq_iff]
        rw [map_neg, rmul, ← rmul cs (χ.prod false), F44.Bridge.prod_mul_self, map_one]
        change _ - -(ρ (χ.prod true) (dg d _)) = _
        have e1 : dg d (-simpleRoot i) = dg d (xv χ (-simpleRoot i)) - ρ (χ.prod false) (ρ (χ.prod true) (dg d (xv χ (-simpleRoot i)))) := by
          conv_lhs => rw [← hsub]
          rw [map_sub, rmul, dg_prod cs χ d hdM hc true, dg_prod cs χ d hdM hc false]
          simp only [Bool.not_true, Bool.not_false]
        have e2 := congrArg (ρ (χ.prod false)) e1
        rw [map_sub, ← rmul cs (χ.prod false) (χ.prod false), F44.Bridge.prod_mul_self, map_one, dg_neg, map_neg, F59.OppAux.prod_simpleRoot_same χ hdi, neg_neg] at e2
        change _ = _ - ρ (χ.prod true) (dg d _) at e2
        rw [sub_neg_eq_add, e2]; abel
      have h3 := FANFLIP.lft_succ cs χ 0 (xv χ (lam1 cs χ d (-simpleRoot i)))
      rw [zero_add, FANFLIP.lft_zero] at h3
      rw [h3, h2, map_neg, neg_neg, rmul, ← rmul cs (χ.prod false), F44.Bridge.prod_mul_self, map_one]
      rfl
    · rw [if_neg h, lft_zero]
      have h1 : lam1 cs χ d a = ρ (χ.prod true) (dg d a) := by
        unfold lam1 F49.tauC
        rw [if_neg]
        rintro ⟨l, hl, h'⟩
        refine h ⟨d.symm l, ?_, dg_eq_neg d (by rw [h', d.apply_symm_apply])⟩
        have := hc (d.symm l)
        rw [d.apply_symm_apply] at this
        cases h2 : χ.colour (d.symm l)
        · rw [h2] at this; exact absurd this hl
        · rfl
      rw [h1, F44.Bridge.xv_eq_iff]
      have e1 := com1 cs χ d hdM hc (xv χ a)
      unfold gam at e1
      rw [← e1, ← map_sub, ← map_sub, hsub]
  com := com1 cs χ d hdM hc
  conj := dg_conj cs d hdM
  cmp a ha b hb hab h := by
    unfold lam1
    rw [← (F49.BaseApi.tau_eq16 cs χ).1, ← (F49.BaseApi.tau_eq16 cs χ).1]
    refine (F44.Bridge.compat_sphi cs hM χ (dg_mem cs d hdM ha) (dg_mem cs d hdM hb) (fun h' => hab (dg_inj d h'))).2 ?_
    exact (emb1 cs χ d hdM hc).compat_lift (van cs d χ) ((F49.OptColind.compat_swap cs χ (sw cs χ) (fun _ => rfl) a ha b hb).2 h)

end swap

end
end SGX

/-! ### Part SXK -/

namespace SGX
open F1 F16 F74 F76 F18 L90SPH ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
set_option linter.unusedSectionVars false

/-- `g = u δ`: `u` in the group, `δ` a diagram automorphism that keeps the colours (`e = false`) or exchanges them (`e = true`) -/
def Typ (Q : CoxFactor) (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)) (e : Bool) : Prop :=
  ∃ (u : Q.G) (δ : Equiv.Perm Q.B), (∀ i j, Q.M (δ i) (δ j) = Q.M i j) ∧ (∀ i, Q.chi.colour (δ i) = xor (Q.chi.colour i) e) ∧
    ∀ i, g (simpleRoot i) = F16.CoxeterSystem.geometricRepresentation Q.cs u (simpleRoot (δ i))

section Maps
variable (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "bf" => F16.CoxeterMatrix.geometricForm Q.M
local notation "ΞΞ" => Xi Q.cs Q.chi ω k

/-- the angle of `ζ^j`, `ζ = exp(iπ/(h + 2))` -/
noncomputable def ang (j : ℕ) : ℝ := Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)

theorem dg_form (δ : Equiv.Perm Q.B) (hδ : ∀ i j, Q.M (δ i) (δ j) = Q.M i j) (x y : Q.B →₀ ℝ) : bf (dg δ x) (dg δ y) = bf x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h']
  | single i c =>
    have : (Finsupp.single i c : Q.B →₀ ℝ) = c • simpleRoot i := by simp [simpleRoot]
    rw [this, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, dg_simple]
    congr 1
    exact F49.BaseApi.form_mapDomain δ (fun k l => (hδ k l).symm) i y

include hω hk in
theorem exists_anti {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 = e.toNat) :
    ∃ τ : XiVtx Q.B → XiVtx Q.B, IsAntiMap Q.cs Q.chi ω k τ g (ang Q j) := by
  obtain ⟨u, δ, hδ, hcol, hg⟩ := he
  have hgy : ∀ y, g y = ρ u (dg δ y) := fun y => by
    have : (g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) = (ρ u) ∘ₗ dg δ := Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
      change g (simpleRoot i) = ρ u (dg δ (simpleRoot i)); rw [hg, dg_simple])
    exact LinearMap.congr_fun this y
  obtain ⟨lam, w, s0, hS⟩ : ∃ lam w s0, ShiftData Q.cs Q.chi (e.toNat : ℤ) lam w (dg δ) s0 := by
    cases e
    · exact ⟨_, _, _, shift0 Q.cs Q.chi Q.irr δ hδ (fun i => by rw [hcol]; simp)⟩
    · exact ⟨_, _, _, shift1 Q.cs Q.chi Q.irr δ hδ (fun i => by rw [hcol]; simp)⟩
  refine ⟨fun v => liftXi (rowT Q.chi (j / 2, u)) (shX lam w (dg δ) (xiT Q.chi 1 v)), ?_, ?_, fun v => rfl, ?_, ?_, ?_⟩
  · intro c hc a ha
    have hc1 := FANIND.xiT_mem Q hω k hk 1 hc
    have ha1 := Finset.mem_image_of_mem (xiT Q.chi 1) ha
    have hc2 := hS.Xi_mem Q.cs Q.chi Q.irr hω hk hc1
    have ha2 := Finset.mem_image_of_mem (shX lam w (dg δ)) ha1
    have hv := (F44.Vert.mem_verts_cpf Q.cs Q.chi _).1 (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc1 ha1)
    have h1 := (ray_row Q.cs Q.chi k hk (shX lam w (dg δ) (xiT Q.chi 1 a)).half (j / 2, u) (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc2 ha2)).1
    refine h1.trans ?_
    have h2 := hS.ray Q.cs Q.chi Q.irr hk hv.1
    have h3 := F74.Equivar.xiRay_xiT Q.cs Q.chi ω k hk 1 c hc a ha
    change rowL Q.chi (j / 2, u) (xiRay Q.chi k (shX lam w (dg δ) (xiT Q.chi 1 a))) = _
    rw [h2, h3]
    have hφ : ang Q j = 2 * Real.pi * ((j / 2 : ℕ) : ℝ) / ((Q.chi.order : ℝ) + 2) + Real.pi * (((e.toNat : ℕ) : ℤ) : ℝ) / ((Q.chi.order : ℝ) + 2) := by
      unfold ang
      have : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) + ((e.toNat : ℕ) : ℝ) := by
        rw [← hj]; exact_mod_cast (Nat.div_add_mod j 2).symm
      rw [this]; push_cast; ring
    unfold cL
    rw [LinearMap.comp_apply, hφ, rotL_add]
    unfold rowL
    rw [LinearMap.comp_apply]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [rotL_apply, sigmaW, hgy]
    · simp [rotL_apply, sigmaW, hgy]
  · intro c hc
    have h1 := Xi_row Q hω k hk (j / 2, u) (hS.Xi_mem Q.cs Q.chi Q.irr hω hk (FANIND.xiT_mem Q hω k hk 1 hc))
    rw [Finset.image_image, Finset.image_image] at h1
    exact h1
  · intro x y
    rw [hgy, hgy, F16.Glue.geometricForm_geometricRepresentation]
    exact dg_form Q δ hδ x y
  · intro w
    obtain ⟨w', h⟩ := dg_conj Q.cs δ hδ w
    exact ⟨u * w' * u⁻¹, fun y => by rw [hgy, hgy, h, rmul, rmul, rinv]⟩
  · intro w
    have hδ' : ∀ i j, Q.M (δ.symm i) (δ.symm j) = Q.M i j := fun i j => by
      have := hδ (δ.symm i) (δ.symm j)
      rw [δ.apply_symm_apply, δ.apply_symm_apply] at this; exact this.symm
    obtain ⟨w', h⟩ := dg_conj Q.cs δ.symm hδ' (u⁻¹ * w * u)
    have hinv : ∀ y, dg δ (dg δ.symm y) = y := fun y => by
      rw [dg_apply, dg_apply, ← Finsupp.mapDomain_comp]; simp
    have hinv' : ∀ y, dg δ.symm (dg δ y) = y := fun y => by
      rw [dg_apply, dg_apply, ← Finsupp.mapDomain_comp]; simp
    refine ⟨w', fun y => ?_⟩
    have h1 := congrArg (dg δ) (h (dg δ y))
    rw [hinv, hinv'] at h1
    rw [hgy, hgy, ← h1, rmul, rmul, rinv']

/-- the pair of maps `T` of the vertices of `CPF(W)` is the action of `z ↦ ζ^j g conj(z)` on the two copies in the doubled fan -/
def IsActionOf (ω : Q.B → Q.B →₀ ℝ) (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)) (j : ℕ) (T : Bool → CPFVtx Q.B → CPFVtx Q.B) : Prop :=
  ∀ b, ∀ v ∈ verts (cpf Q.cs Q.chi), T b v ∈ verts (cpf Q.cs Q.chi) ∧ xiRay Q.chi k ⟨b, T b v⟩ = cL g (ang Q j) (xiRay Q.chi k ⟨b, v⟩)

include hω hk in
theorem fan : IsCompleteFan ⊤ (xiRay Q.chi k) ΞΞ := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk

include hω hk in
theorem halves : ∀ (b : Bool) (s : Finset (CPFVtx Q.B)), s.image (XiVtx.mk b) ∈ ΞΞ ↔ s ∈ cpf Q.cs Q.chi :=
  F74.xi_half_faces Q.cs Q.chi ω k (L90SPH.u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk)

include hω hk in
theorem sing_Xi {b : Bool} {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : {(⟨b, v⟩ : XiVtx Q.B)} ∈ ΞΞ := by
  have h1 := (halves Q hω hk b {v}).2 ((Finset.mem_filter.1 hv).2)
  rwa [Finset.image_singleton] at h1

include hω hk in
/-- every action of the map is an antilinear symmetry of the doubled fan -/
theorem action_anti {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 = e.toNat) {T : Bool → CPFVtx Q.B → CPFVtx Q.B}
    (hT : IsActionOf Q ω k g j T) : IsAntiMap Q.cs Q.chi ω k (FANIND.lift2 T) g (ang Q j) := by
  obtain ⟨τ, hτ⟩ := exists_anti Q hω hk he hj
  have hF := fan Q hω hk
  have hcx := fan_cx hF
  have h1 : ∀ c ∈ ΞΞ, ∀ a ∈ c, FANIND.lift2 T a = τ a := fun c hc a ha => by
    obtain ⟨h2, h3⟩ := hT a.half a.vtx (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc ha)
    refine ray_eq Q.cs Q.chi hF (sing_Xi Q hω hk h2) (hcx.2 _ (hτ.face c hc) _ (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ ha))) ?_
    rw [hτ.ray c hc a ha]; exact h3
  exact ⟨fun c hc a ha => by rw [h1 c hc a ha, hτ.ray c hc a ha], fun c hc => by rw [Finset.image_congr (g := τ) (h1 c hc)]; exact hτ.face c hc, fun _ => rfl, hτ.iso, hτ.nor, hτ.nor'⟩

include hω hk in
/-- existence of the action -/
theorem action_exists {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 = e.toNat) :
    ∃ T : Bool → CPFVtx Q.B → CPFVtx Q.B, IsActionOf Q ω k g j T := by
  obtain ⟨τ, hτ⟩ := exists_anti Q hω hk he hj
  refine ⟨fun b v => (τ ⟨b, v⟩).vtx, fun b v hv => ?_⟩
  have h1 := sing_Xi Q hω hk (b := b) hv
  have h2 : (⟨b, (τ ⟨b, v⟩).vtx⟩ : XiVtx Q.B) = τ ⟨b, v⟩ := by
    have := hτ.half ⟨b, v⟩
    calc (⟨b, (τ ⟨b, v⟩).vtx⟩ : XiVtx Q.B) = ⟨(τ ⟨b, v⟩).half, (τ ⟨b, v⟩).vtx⟩ := by rw [this]
      _ = _ := rfl
  refine ⟨F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (hτ.face _ h1) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)), ?_⟩
  rw [h2]; exact hτ.ray _ h1 _ (Finset.mem_singleton_self _)

include hω hk in

theorem cm_B1 {T : Bool → CPFVtx Q.B → CPFVtx Q.B} {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {φ : ℝ} (hτ : IsAntiMap Q.cs Q.chi ω k (FANIND.lift2 T) g φ) :
    (∀ b, IsPure (orbitC (cpf Q.cs Q.chi) (T b)) ∧ IsCM (orbitC (cpf Q.cs Q.chi) (T b))) ∧
      ((dim (orbitC (cpf Q.cs Q.chi) (T false)) + 1) + (dim (orbitC (cpf Q.cs Q.chi) (T true)) + 1) = (Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) ∧
        ∀ F ∈ facets (orbitS ΞΞ {FANIND.lift2 T}), (F.card : ℤ) = (Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) ∧
          (cnt1 F : ℤ) = dim (orbitC (cpf Q.cs Q.chi) (T false)) + 1 ∧ (F.card : ℤ) - cnt1 F = dim (orbitC (cpf Q.cs Q.chi) (T true)) + 1) := by
  classical
  have hF := fan Q hω hk
  have hX := halves Q hω hk
  have hcxP := F16.cpf_isComplex Q.cs Q.chi
  set Ψ := orbitS ΞΞ {FANIND.lift2 T} with hΨ
  have hsph : IsHomologySphere Ψ ((Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1) := orbit_sphere hF hτ.ray hτ.face
  have hB := sentenceB Q.cs Q.chi Q.irr hω hk hF hτ
  have e1 : (FANIND.lift2 '' {T} : Set (XiVtx Q.B → XiVtx Q.B)) = {FANIND.lift2 T} := Set.image_singleton
  have e2 : ∀ b, FANIND.pr {T} b = {T b} := fun b => Set.image_singleton
  have hhalf : ∀ b, induced Ψ (halfAtoms Ψ b) = (orbitS (cpf Q.cs Q.chi) {T b}).image (Finset.map (F74.RowIso.atomEmb b)) := fun b => by
    have := FANIND.half_eq (𝒯 := {T}) hF.1 hX b
    rwa [e1, e2] at this
  have hcov := FANIND.hf2_cover (𝒯 := {T}) hF.1 hX
  have hdis := FANIND.hf2_disj (𝒯 := {T}) hF.1 hX
  rw [e1] at hcov hdis
  have hiso : ∀ b, F11.SimpIso (induced Ψ (halfAtoms Ψ b)) (orbitS (cpf Q.cs Q.chi) {T b}) := fun b => by
    rw [hhalf b]; exact F11.Iso.simpIso_symm _ _ (F11.Iso.simpIso_image _ _ (orbitS_isComplex hcxP))
  -- a facet and its count
  obtain ⟨F₀, hF₀, -, hF₀c⟩ := F1.Sphere.sphere_facet _ _ hsph ∅ hsph.1.1
  have hfacet : ∀ F ∈ Ψ, (F.card : ℤ) = (Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) : ℤ) - 1 + 1 → F ∈ facets Ψ := fun F hF' hc =>
    mem_fc.2 ⟨hF', fun t ht h => Finset.eq_of_subset_of_card_le h (by have := F1.Sphere.sphere_card_le _ _ hsph t ht; omega)⟩
  have hle : cnt1 F₀ ≤ F₀.card := by unfold cnt1; exact Finset.card_filter_le _ _
  have hsup : ∀ b, ∀ S ∈ orbitS (cpf Q.cs Q.chi) {T b}, ∃ F ∈ Ψ, S.map (F74.RowIso.atomEmb b) ⊆ F ∧ (F.card = F₀.card) ∧ cnt1 F = cnt1 F₀ ∧ ∀ A ∈ S.map (F74.RowIso.atomEmb b), ∀ v ∈ A.val, v.half = b := by
    intro b S hS
    have h1 : S.map (F74.RowIso.atomEmb b) ∈ induced Ψ (halfAtoms Ψ b) := by rw [hhalf b]; exact Finset.mem_image_of_mem _ hS
    unfold induced at h1
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
    obtain ⟨F, hF1, hF2, hF3⟩ := F1.Sphere.sphere_facet _ _ hsph _ h2
    exact ⟨F, hF1, hF2, by omega, hB F (hfacet F hF1 hF3) F₀ (hfacet F₀ hF₀ hF₀c), fun A hA => (Finset.mem_filter.1 (h3 hA)).2⟩
  have hd0 : ∀ S ∈ orbitS (cpf Q.cs Q.chi) {T false}, S.card ≤ cnt1 F₀ := fun S hS => by
    obtain ⟨F, h1, h2, h3, h4, h5⟩ := hsup false S hS
    rw [← h4, ← Finset.card_map (F74.RowIso.atomEmb false)]
    unfold cnt1
    exact Finset.card_le_card fun A hA => Finset.mem_filter.2 ⟨h2 hA, h5 A hA⟩
  have hd1 : ∀ S ∈ orbitS (cpf Q.cs Q.chi) {T true}, S.card ≤ F₀.card - cnt1 F₀ := fun S hS => by
    obtain ⟨F, h1, h2, h3, h4, h5⟩ := hsup true S hS
    rw [← h4, ← h3, ← Finset.card_map (F74.RowIso.atomEmb true)]
    have h6 := Finset.card_filter_add_card_filter_not (s := F) (fun A => ∀ v ∈ A.val, v.half = false)
    have h7 : (S.map (F74.RowIso.atomEmb true)).card ≤ (F.filter fun A => ¬ ∀ v ∈ A.val, v.half = false).card := by
      refine Finset.card_le_card fun A hA => Finset.mem_filter.2 ⟨h2 hA, fun h => ?_⟩
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val ((mem_orbitS.1 h1).1 (h2 hA)))).2.1
      exact Bool.false_ne_true ((h v hv).symm.trans (h5 A hA v hv))
    unfold cnt1
    omega
  have hs0 := Finset.sup_le hd0
  have hs1 := Finset.sup_le hd1
  obtain ⟨c0, c1, hd⟩ := cm_halves Ψ _ hsph (halfAtoms Ψ false) (halfAtoms Ψ true) hcov.ge hdis _ _ (hiso false) (hiso true) (by unfold dim; omega)
  rw [orbitS_singleton] at c0 c1 hd
  rw [orbitS_singleton] at hd
  have e3 : dim (orbitC (cpf Q.cs Q.chi) (T false)) + 1 ≤ cnt1 F₀ := by rw [← orbitS_singleton]; unfold dim; omega
  have e4 : dim (orbitC (cpf Q.cs Q.chi) (T true)) + 1 ≤ ((F₀.card - cnt1 F₀ : ℕ) : ℤ) := by rw [← orbitS_singleton]; unfold dim; omega
  refine ⟨fun b => ?_, by omega, fun F hF' => ?_⟩
  · cases b
    · exact ⟨F10.isPure_of_isCM _ c0, c0⟩
    · exact ⟨F10.isPure_of_isCM _ c1, c1⟩
  · have h1 := hB F hF' F₀ (hfacet F₀ hF₀ hF₀c)
    obtain ⟨h2, h3⟩ := mem_fc.1 hF'
    obtain ⟨F', hF1, hF2, hF3⟩ := F1.Sphere.sphere_facet _ _ hsph _ h2
    have h4 : F = F' := h3 F' hF1 hF2
    rw [← h4] at hF3
    omega

end Maps
end SGX

/-! ### Part SXT -/

namespace SGX
open F1 F16

set_option linter.unusedSectionVars false

section Nor
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem nor_symm {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} (h : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)) : ∀ w : W, ∃ w' : W, ∀ y, ρ w (g y) = g (ρ w' y) := by
  classical
  let R : Set ((B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := Set.range fun w : W => (ρ w : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
  have hR : R.Finite := Set.finite_range _
  have : Finite R := hR.to_subtype
  let f : R → R := fun A => ⟨(g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ A.1 ∘ₗ (g.symm : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)), by
    obtain ⟨w, hw⟩ := A.2
    obtain ⟨w', h'⟩ := h w
    refine ⟨w', LinearMap.ext fun y => ?_⟩
    have := h' (g.symm y)
    rw [g.apply_symm_apply] at this
    rw [← hw]; exact this.symm⟩
  have hinj : Function.Injective f := fun A A' hA => by
    refine Subtype.ext (LinearMap.ext fun y => g.injective ?_)
    have := LinearMap.congr_fun (congrArg Subtype.val hA) (g y)
    change g (A.1 (g.symm (g y))) = g (A'.1 (g.symm (g y))) at this
    rwa [g.symm_apply_apply] at this
  intro w
  obtain ⟨A, hA⟩ := Finite.surjective_of_injective hinj ⟨ρ w, w, rfl⟩
  obtain ⟨w', hw'⟩ := A.2
  refine ⟨w', fun y => ?_⟩
  have := LinearMap.congr_fun (congrArg Subtype.val hA) (g y)
  change g (A.1 (g.symm (g y))) = ρ w (g y) at this
  rw [← this, g.symm_apply_apply, ← hw']

theorem simple_apply (i j : B) : (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := by simp [simpleRoot, Finsupp.single_apply]

/-- the vector of a reflection in the group has coefficients of one sign -/
theorem one_sign {c : B →₀ ℝ} (hc0 : c ≠ 0) {w : W} (hw : ∀ y, ρ w y = y - (2 * bf c y) • c) : (∀ j, 0 ≤ c j) ∨ (∀ j, c j ≤ 0) := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    have h1 := hw c
    rw [F16.Glue.geometricRepresentation_one_apply] at h1
    have h2 := sub_eq_self.1 h1.symm
    rcases smul_eq_zero.1 h2 with h3 | h3
    · have := F16.Glue.geometricForm_pos cs c hc0; linarith
    · exact hc0 h3
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  have h1 : F9.IsNonpos (ρ w (simpleRoot i)) := F9.Glue.nonpos_of_length_gt cs w i hi
  rw [hw] at h1
  have h2 : ∀ j, (simpleRoot i : B →₀ ℝ) j ≤ (2 * bf c (simpleRoot i)) * c j := fun j => by
    have := h1 j
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have h3 : ∀ j, 0 ≤ (2 * bf c (simpleRoot i)) * c j := fun j => le_trans (by rw [simple_apply]; split_ifs <;> norm_num) (h2 j)
  have h4 : 2 * bf c (simpleRoot i) ≠ 0 := fun h => by
    have := h2 i
    rw [h, zero_mul, simple_apply, if_pos rfl] at this; linarith
  rcases lt_or_gt_of_ne h4 with h | h
  · exact Or.inr fun j => nonpos_of_mul_nonneg_right (h3 j) h
  · exact Or.inl fun j => nonneg_of_mul_nonneg_right (h3 j) h

theorem form_sum (c y : B →₀ ℝ) : bf c y = ∑ j, c j * bf (simpleRoot j) y := by
  have h : c = ∑ j, c j • (simpleRoot j : B →₀ ℝ) := by
    ext l; rw [Finsupp.finsetSum_apply]; simp [simple_apply]
  conv_lhs => rw [h]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem normal_form {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} (hiso : ∀ x y, bf (g x) (g y) = bf x y) (hnor : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)) :
    ∃ (u : W) (δ : Equiv.Perm B), (∀ i j, M (δ i) (δ j) = M i j) ∧ ∀ i, g (simpleRoot i) = ρ u (simpleRoot (δ i)) := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hω' : ∀ i j, bf (simpleRoot i) (ω j) = if i = j then 1 else 0 := fun i j => hω j i
  set x := ∑ j, ω j with hx
  have hx1 : ∀ i, bf (simpleRoot i) x = 1 := fun i => by rw [hx, map_sum, Finset.sum_congr rfl fun j _ => hω' i j]; simp
  obtain ⟨u, hu⟩ := dom cs (g x)
  set z := ρ u⁻¹ (g x) with hz
  have hnor' := nor_symm cs hnor
  -- the vectors `g' α_i`
  have hA : ∀ i, ∀ j, 0 ≤ (ρ u⁻¹ (g (simpleRoot i))) j := by
    intro i
    set c := ρ u⁻¹ (g (simpleRoot i)) with hc
    have hbc : ∀ y, bf c (ρ u⁻¹ (g y)) = bf (simpleRoot i) y := fun y => by
      rw [hc, F16.Glue.geometricForm_geometricRepresentation, hiso]
    have hc0 : c ≠ 0 := fun h => by
      have := hbc x
      rw [h, map_zero, LinearMap.zero_apply, hx1] at this; exact zero_ne_one this
    obtain ⟨w', hw'⟩ := hnor (cs.simple i)
    have hw : ∀ y, ρ (u⁻¹ * w' * u) y = y - (2 * bf c y) • c := fun y => by
      have h1 := hw' (g.symm (ρ u y))
      rw [g.apply_symm_apply] at h1
      have h2 := hbc (g.symm (ρ u y))
      rw [g.apply_symm_apply, rinv] at h2
      rw [rmul, rmul, ← h1, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_sub, map_smul, map_smul, g.apply_symm_apply, rinv, ← h2]
    rcases one_sign cs hc0 hw with h | h
    · exact h
    · exfalso
      have h1 := hbc x
      rw [hx1, form_sum] at h1
      have : ∑ j, c j * bf (simpleRoot j) (ρ u⁻¹ (g x)) ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hu j)
      linarith
  have hB : ∀ i, ∀ j, 0 ≤ (g.symm (ρ u (simpleRoot i))) j := by
    intro i
    set c := g.symm (ρ u (simpleRoot i)) with hc
    have hbc : ∀ y, bf c y = bf (simpleRoot i) (ρ u⁻¹ (g y)) := fun y => by
      rw [← hiso, hc, g.apply_symm_apply, bf_inv cs, inv_inv]
    have hc0 : c ≠ 0 := fun h => by
      have h1 := congrArg g h
      rw [hc, g.apply_symm_apply, map_zero] at h1
      have h2 := congrArg (ρ u⁻¹) h1
      rw [rinv, map_zero] at h2
      have := DFunLike.congr_fun h2 i
      rw [simple_apply, if_pos rfl] at this; exact one_ne_zero this
    obtain ⟨w', hw'⟩ := hnor' (u * cs.simple i * u⁻¹)
    have hw : ∀ y, ρ w' y = y - (2 * bf c y) • c := fun y => g.injective (by
      rw [← hw', map_sub, map_smul, hbc, hc, g.apply_symm_apply, rmul, rmul, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, rinv'])
    rcases one_sign cs hc0 hw with h | h
    · exact h
    · exfalso
      have h1 := hbc x
      have h2 : 0 ≤ bf (simpleRoot i) (ρ u⁻¹ (g x)) := hu i
      rw [← h1, form_sum] at h2
      simp only [hx1, mul_one] at h2
      have h3 : ∑ j, c j = 0 := le_antisymm (Finset.sum_nonpos fun j _ => h j) h2
      have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => h j).1 h3
      exact hc0 (Finsupp.ext fun j => h4 j (Finset.mem_univ _))
  have hnorm : ∀ i, bf (simpleRoot i) (simpleRoot i) = 1 := fun i => F16.Glue.geometricForm_simpleRoot_self i
  -- `g'` permutes the simple roots
  have hperm : ∀ i, ∃ j, ρ u⁻¹ (g (simpleRoot i)) = simpleRoot j := by
    intro i
    set c := ρ u⁻¹ (g (simpleRoot i)) with hc
    have hne : ∃ j, 0 < c j := by
      by_contra h
      push Not at h
      have h1 : c = 0 := Finsupp.ext fun j => le_antisymm (h j) (hA i j)
      have h2 := hnorm i
      rw [← hiso, ← F16.Glue.geometricForm_geometricRepresentation cs u⁻¹, ← hc, h1, map_zero] at h2
      exact zero_ne_one h2
    obtain ⟨j, hj⟩ := hne
    have h1 : simpleRoot i = ∑ l, c l • g.symm (ρ u (simpleRoot l)) := by
      have h2 : c = ∑ l, c l • (simpleRoot l : B →₀ ℝ) := by ext m; rw [Finsupp.finsetSum_apply]; simp [simple_apply]
      have h3 : simpleRoot i = g.symm (ρ u c) := by rw [hc, rinv', g.symm_apply_apply]
      rw [h3]
      conv_lhs => rw [h2]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul]
    set c' := g.symm (ρ u (simpleRoot j)) with hc'
    have h2 : ∀ m, m ≠ i → c' m = 0 := fun m hm => by
      have h3 := DFunLike.congr_fun h1 m
      rw [simple_apply, if_neg (Ne.symm hm), Finsupp.finsetSum_apply] at h3
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by rw [Finsupp.smul_apply]; exact mul_nonneg (hA i l) (hB l m))).1 h3.symm j (Finset.mem_univ _)
      rw [Finsupp.smul_apply, smul_eq_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left hj.ne'
    have h3 : c' = c' i • simpleRoot i := by
      ext m
      rw [Finsupp.smul_apply, simple_apply, smul_eq_mul]
      split_ifs with h
      · rw [← h, mul_one]
      · rw [h2 m (Ne.symm h), mul_zero]
    have h4 : bf c' c' = 1 := by
      rw [← hiso, hc', g.apply_symm_apply, F16.Glue.geometricForm_geometricRepresentation, hnorm]
    rw [h3, map_smul, map_smul, LinearMap.smul_apply, hnorm, smul_eq_mul, smul_eq_mul, mul_one] at h4
    have h5 : c' i = 1 := by nlinarith [hB j i]
    refine ⟨j, ?_⟩
    rw [h5, one_smul] at h3
    rw [hc, ← h3, hc', g.apply_symm_apply, rinv]
  choose d hd using hperm
  have hdinj : Function.Injective d := fun i i' h => by
    have h1 := (hd i).trans ((congrArg simpleRoot h).trans (hd i').symm)
    have h2 := g.injective (rho_inj cs u⁻¹ h1)
    have h3 := DFunLike.congr_fun h2 i
    rw [simple_apply, simple_apply, if_pos rfl] at h3
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h3; exact one_ne_zero h3
  have hform : ∀ i j, bf (simpleRoot (d i)) (simpleRoot (d j)) = bf (simpleRoot i) (simpleRoot j) := fun i j => by
    rw [← hd, ← hd, F16.Glue.geometricForm_geometricRepresentation, hiso]
  -- the matrix entries are not 0
  have hM0 : ∀ i j, M i j ≠ 0 := fun i j h => by
    have hij : i ≠ j := fun h' => by rw [h', M.diagonal] at h; exact one_ne_zero h
    have h1 : bf (simpleRoot i) (simpleRoot j) = -1 := by rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h]; simp
    have h2 : (simpleRoot i + simpleRoot j : B →₀ ℝ) ≠ 0 := fun h3 => by
      have := DFunLike.congr_fun h3 i
      rw [Finsupp.add_apply, simple_apply, simple_apply, if_pos rfl, if_neg (Ne.symm hij)] at this
      norm_num at this
    have h3 := F16.Glue.geometricForm_pos cs _ h2
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hnorm, hnorm, F16.Glue.geometricForm_comm (simpleRoot j), h1] at h3
    norm_num at h3
  refine ⟨u, Equiv.ofBijective d (Finite.injective_iff_bijective.1 hdinj), fun i j => ?_, fun i => ?_⟩
  · have h1 := hform i j
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_inj] at h1
    have hr : ∀ m : ℕ, m ≠ 0 → Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := fun m hm =>
      ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg m), div_le_self Real.pi_pos.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm)⟩
    have h2 := Real.injOn_cos (hr _ (hM0 _ _)) (hr _ (hM0 _ _)) h1
    have h3 : (M (d i) (d j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hM0 _ _)
    have h4 : (M i j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hM0 _ _)
    rw [div_eq_div_iff h3 h4] at h2
    exact_mod_cast (mul_left_cancel₀ Real.pi_pos.ne' h2).symm
  · change g (simpleRoot i) = ρ u (simpleRoot (d i))
    rw [← hd, rinv']

/-- a diagram automorphism of a connected diagram keeps the colours or exchanges them -/
theorem colour_type (hM : IsIrreducible M) (χ : Bicolouring cs) (δ : Equiv.Perm B) (hδ : ∀ i j, M (δ i) (δ j) = M i j) : ∃ e : Bool, ∀ i, χ.colour (δ i) = xor (χ.colour i) e := by
  obtain ⟨⟨i₀⟩, hconn⟩ := hM
  refine ⟨xor (χ.colour i₀) (χ.colour (δ i₀)), fun i => ?_⟩
  have h := (SimpleGraph.reachable_iff_reflTransGen i₀ i).1 (hconn.preconnected i₀ i)
  induction h with
  | refl => cases χ.colour i₀ <;> cases χ.colour (δ i₀) <;> rfl
  | @tail a b _ h2 ih =>
    have h3 := F16.Glue.colour_ne_of_adj χ h2
    have h4 : (coxeterGraph M).Adj (δ a) (δ b) := (adj_iff _ _).2 ⟨fun h => ((adj_iff a b).1 h2).1 (δ.injective h), by rw [hδ]; exact ((adj_iff a b).1 h2).2⟩
    have h5 := F16.Glue.colour_ne_of_adj χ h4
    cases h6 : χ.colour a <;> cases h7 : χ.colour b <;> cases h8 : χ.colour (δ a) <;> cases h9 : χ.colour (δ b) <;> simp_all

end Nor
end SGX

/-! ### Part SXL -/

namespace SGX
open F1 F16 F74 F76 F18 L90SPH ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
set_option linter.unusedSectionVars false

/-- the real linear map `z ↦ exp(iφ) g z` (`c = false`) or `z ↦ exp(iφ) g conj(z)` (`c = true`) of `V ⊗ ℂ = V × V` -/
noncomputable def tL {B : Type} (c : Bool) (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  rotL B φ ∘ₗ LinearMap.prodMap (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (cond c (-(g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)))

theorem tL_true {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) : tL true g φ = cL g φ := rfl

theorem tL_false {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : tL false g φ z = rotL B φ (g z.1, g z.2) := rfl

theorem tL_rot {B : Type} (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : tL false g φ (rotL B θ z) = rotL B θ (tL false g φ z) := by
  rw [tL_false, tL_false, rotL_comm]
  congr 1
  simp only [rotL_apply, map_sub, map_add, map_smul]

section Lin
variable (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)

local notation "ΞΞ" => Xi Q.cs Q.chi ω k

theorem lin_bound {L : ((Q.B →₀ ℝ) × (Q.B →₀ ℝ)) →ₗ[ℝ] ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))} (hL : ∀ z, L (rotL Q.B (Real.pi / 2) z) = rotL Q.B (Real.pi / 2) (L z))
    {T : CPFVtx Q.B → CPFVtx Q.B} {b : Bool} (hT0 : ∀ v ∈ verts (cpf Q.cs Q.chi), xiRay Q.chi k ⟨b, T v⟩ = L (xiRay Q.chi k ⟨b, v⟩))
    {S : Finset (AtomOf (CPFVtx Q.B))} (hS : S ∈ orbitS (cpf Q.cs Q.chi) {T}) : 2 * S.card ≤ Module.finrank ℝ (LinearMap.ker (L - 1)) := by
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hS
  have hd := disj hcx h1
  let r0 : CPFVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => xiRay Q.chi k ⟨b, v⟩
  let r1 : CPFVtx Q.B → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := fun v => rotL Q.B (Real.pi / 2) (r0 v)
  have hker : ∀ z, z ∈ LinearMap.ker (L - 1) ↔ L z = z := fun z => by rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have hf0 : ∀ A ∈ S, orbitSum r0 A ∈ LinearMap.ker (L - 1) := by
    intro A hA
    obtain ⟨hAX, -, hAT, -⟩ := mem_atomsS.1 (atom_val (h1 hA))
    rw [hker]
    have hT := inv_singleton.1 hAT
    unfold orbitSum
    exact inv_sum (r := r0) (θ := T) (fun v hv => hT0 v (cpf_face_subset_verts Q.cs Q.chi _ hAX hv)) hT
  have hr1 : ∀ A : AtomOf (CPFVtx Q.B), orbitSum r1 A = rotL Q.B (Real.pi / 2) (orbitSum r0 A) := fun A => by
    unfold orbitSum; rw [map_sum]
  have hf1 : ∀ A ∈ S, orbitSum r1 A ∈ LinearMap.ker (L - 1) := by
    intro A hA
    rw [hker, hr1, hL, (hker _).1 (hf0 A hA)]
  let F : S ⊕ S → (Q.B →₀ ℝ) × (Q.B →₀ ℝ) := Sum.elim (fun A => orbitSum r0 A.1) (fun A => orbitSum r1 A.1)
  have hF : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : AtomOf (CPFVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inl ⟨A, h⟩) else 0
    let β : AtomOf (CPFVtx Q.B) → ℝ := fun A => if h : A ∈ S then c (Sum.inr ⟨A, h⟩) else 0
    have hα : ∀ x : S, α x.1 = c (Sum.inl x) := fun x => by simp [α]
    have hβ : ∀ x : S, β x.1 = c (Sum.inr x) := fun x => by simp [β]
    have e1 : ∑ A ∈ S, α A • orbitSum r0 A + ∑ A ∈ S, β A • orbitSum r1 A = 0 := by
      have h := hc
      rw [Fintype.sum_sum_type] at h
      rw [← S.sum_coe_sort fun A => α A • orbitSum r0 A, ← S.sum_coe_sort fun A => β A • orbitSum r1 A, ← h]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [hα]; rfl
      · exact Finset.sum_congr rfl fun x _ => by rw [hβ]; rfl
    rw [sum_cf hd α r0, sum_cf hd β r1] at e1
    have hy := pts_indep Q h2
    let θ : CPFVtx Q.B → ℝ := fun v => xiAngle Q.chi k ⟨b, v⟩
    have e2 : ∑ v ∈ S.biUnion AtomOf.val, (cf S α v * Real.cos (θ v) - cf S β v * Real.sin (θ v)) • v.pt = 0 := by
      have h := congrArg Prod.fst e1
      rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, ← Finset.sum_add_distrib] at h
      rw [← Prod.fst_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [r1, r0, rotL_apply, xiRay, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_fst]
      module
    have e3 : ∑ v ∈ S.biUnion AtomOf.val, (cf S α v * Real.sin (θ v) + cf S β v * Real.cos (θ v)) • v.pt = 0 := by
      have h := congrArg Prod.snd e1
      rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, ← Finset.sum_add_distrib] at h
      rw [← Prod.snd_zero (M := Q.B →₀ ℝ) (N := Q.B →₀ ℝ), ← h]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [r1, r0, rotL_apply, xiRay, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Prod.smul_snd]
      module
    have key : ∀ A ∈ S, α A = 0 ∧ β A = 0 := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      have hvU : v ∈ S.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
      have g1 := eq_zero_of (ρ := fun v : CPFVtx Q.B => v.pt) hy e2 hvU
      have g2 := eq_zero_of (ρ := fun v : CPFVtx Q.B => v.pt) hy e3 hvU
      rw [cf_eq hd α hA hv, cf_eq hd β hA hv] at g1 g2
      have g3 := Real.sin_sq_add_cos_sq (θ v)
      constructor
      · linear_combination (Real.cos (θ v)) * g1 + (Real.sin (θ v)) * g2 - (α A) * g3
      · linear_combination (-Real.sin (θ v)) * g1 + (Real.cos (θ v)) * g2 - (β A) * g3
    rintro (x | x)
    · rw [← hα]; exact (key x.1 x.2).1
    · rw [← hβ]; exact (key x.1 x.2).2
  have h3 := finrank_span_eq_card hF
  have h4 : Submodule.span ℝ (Set.range F) ≤ LinearMap.ker (L - 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hf0 x.1 x.2
    · exact hf1 x.1 x.2
  have h5 := Submodule.finrank_mono h4
  rw [h3, Fintype.card_sum, Fintype.card_coe] at h5
  omega

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation Q.cs

/-- the pair of maps `T` is the action of `z ↦ ζ^j g z` (`c = false`) or `z ↦ ζ^j g conj(z)` (`c = true`) on the two copies -/
def IsAct (k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))) (c : Bool) (g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)) (j : ℕ) (b : Bool) (T : CPFVtx Q.B → CPFVtx Q.B) : Prop :=
  ∀ v ∈ verts (cpf Q.cs Q.chi), T v ∈ verts (cpf Q.cs Q.chi) ∧ xiRay Q.chi k ⟨b, T v⟩ = tL c g (ang Q j) (xiRay Q.chi k ⟨b, v⟩)

include hω hk in
/-- the complex linear symmetry of the doubled fan -/
theorem exists_lin {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 = e.toNat) :
    ∃ τ : XiVtx Q.B → XiVtx Q.B, (∀ c ∈ ΞΞ, ∀ a ∈ c, xiRay Q.chi k (τ a) = tL false g (ang Q j) (xiRay Q.chi k a)) ∧ (∀ c ∈ ΞΞ, c.image τ ∈ ΞΞ) ∧ ∀ v, (τ v).half = v.half := by
  obtain ⟨τ, hτ⟩ := exists_anti Q hω hk he hj
  refine ⟨fun v => τ (xiT Q.chi 1 v), fun c hc a ha => ?_, fun c hc => ?_, fun v => by rw [hτ.half]; rfl⟩
  · rw [hτ.ray _ (FANIND.xiT_mem Q hω k hk 1 hc) _ (Finset.mem_image_of_mem _ ha), F74.Equivar.xiRay_xiT Q.cs Q.chi ω k hk 1 c hc a ha, cL_apply, tL_false, rotL_apply]
    have h1 : ∀ y : Q.B →₀ ℝ, ρ 1 y = y := fun y => by rw [map_one]; rfl
    have h2 : sigmaW Q.cs 1 (xiRay Q.chi k a) = ((xiRay Q.chi k a).1, -(xiRay Q.chi k a).2) := by
      refine Prod.ext (h1 _) ?_
      change -(ρ 1 (xiRay Q.chi k a).2) = _; rw [h1]
    rw [h2]
    simp only [map_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  · have := hτ.face _ (FANIND.xiT_mem Q hω k hk 1 hc)
    rwa [Finset.image_image] at this

include hω hk in
/-- each orbit complex of a map `z ↦ ζ^j g z` or `z ↦ ζ^j g conj(z)`, `j` of the parity of `e(g)`, on each copy, is pure and Cohen-Macaulay. -/
theorem act_cm {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 = e.toNat) {c b : Bool} {T : CPFVtx Q.B → CPFVtx Q.B}
    (hT : IsAct Q k c g j b T) : IsPure (orbitC (cpf Q.cs Q.chi) T) ∧ IsCM (orbitC (cpf Q.cs Q.chi) T) := by
  have hF := fan Q hω hk
  have hX := halves Q hω hk
  have hcxP := F16.cpf_isComplex Q.cs Q.chi
  -- a pair of maps with `T` on the copy `b`
  obtain ⟨τ, hτr, hτf, hτh⟩ : ∃ τ : XiVtx Q.B → XiVtx Q.B, (∀ c' ∈ ΞΞ, ∀ a ∈ c', xiRay Q.chi k (τ a) = tL c g (ang Q j) (xiRay Q.chi k a)) ∧ (∀ c' ∈ ΞΞ, c'.image τ ∈ ΞΞ) ∧ ∀ v, (τ v).half = v.half := by
    cases c
    · exact exists_lin Q hω hk he hj
    · obtain ⟨τ, hτ⟩ := exists_anti Q hω hk he hj; exact ⟨τ, hτ.ray, hτ.face, hτ.half⟩
  let T' : Bool → CPFVtx Q.B → CPFVtx Q.B := fun b v => (τ ⟨b, v⟩).vtx
  have hmk : ∀ b v, (⟨b, T' b v⟩ : XiVtx Q.B) = τ ⟨b, v⟩ := fun b v => by
    have := hτh ⟨b, v⟩
    calc (⟨b, T' b v⟩ : XiVtx Q.B) = ⟨(τ ⟨b, v⟩).half, (τ ⟨b, v⟩).vtx⟩ := by rw [this]
      _ = _ := rfl
  have hT' : ∀ b, IsAct Q k c g j b (T' b) := fun b v hv => by
    have h1 := sing_Xi Q hω hk (b := b) hv
    refine ⟨F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (hτf _ h1) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)), ?_⟩
    rw [hmk]; exact hτr _ h1 _ (Finset.mem_singleton_self _)
  have hTT : ∀ v ∈ verts (cpf Q.cs Q.chi), T v = T' b v := fun v hv => by
    have h1 := ray_eq Q.cs Q.chi hF (sing_Xi Q hω hk (b := b) (hT v hv).1) (sing_Xi Q hω hk (b := b) (hT' b v hv).1) (by rw [(hT v hv).2, (hT' b v hv).2])
    exact congrArg XiVtx.vtx h1
  have horb : orbitC (cpf Q.cs Q.chi) T = orbitC (cpf Q.cs Q.chi) (T' b) := by
    rw [← orbitS_singleton, ← orbitS_singleton]
    have hinv : ∀ s ∈ cpf Q.cs Q.chi, (Inv {T} s ↔ Inv {T' b} s) := fun s hs => by
      rw [inv_singleton, inv_singleton, Finset.image_congr fun v hv => hTT v (cpf_face_subset_verts Q.cs Q.chi _ hs hv)]
    have hat : atomsS (cpf Q.cs Q.chi) {T} = atomsS (cpf Q.cs Q.chi) {T' b} := by
      ext s
      rw [mem_atomsS, mem_atomsS]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (hinv s h1).1 h3, fun t ht hts hn hi => h4 t ht hts hn ((hinv t ht).2 hi)⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (hinv s h1).2 h3, fun t ht hts hn hi => h4 t ht hts hn ((hinv t ht).1 hi)⟩
    unfold orbitS; rw [hat]
  rw [horb]
  have hlift : ∀ v, FANIND.lift2 T' v = τ v := fun v => hmk v.half v.vtx
  cases c
  · -- complex linear
    have hτr2 : ∀ c' ∈ ΞΞ, ∀ a ∈ c', xiRay Q.chi k (FANIND.lift2 T' a) = tL false g (ang Q j) (xiRay Q.chi k a) := fun c' hc' a ha => by rw [hlift]; exact hτr c' hc' a ha
    have hτf2 : ∀ c' ∈ ΞΞ, c'.image (FANIND.lift2 T') ∈ ΞΞ := fun c' hc' => by rw [show FANIND.lift2 T' = τ from funext hlift]; exact hτf c' hc'
    have hsph : IsHomologySphere (orbitS ΞΞ {FANIND.lift2 T'}) ((Module.finrank ℝ (LinearMap.ker (tL false g (ang Q j) - 1)) : ℤ) - 1) := orbit_sphere hF hτr2 hτf2
    have e1 : (FANIND.lift2 '' {T'} : Set (XiVtx Q.B → XiVtx Q.B)) = {FANIND.lift2 T'} := Set.image_singleton
    have e2 : ∀ b, FANIND.pr {T'} b = {T' b} := fun b => Set.image_singleton
    have hhalf : ∀ b, induced (orbitS ΞΞ {FANIND.lift2 T'}) (halfAtoms (orbitS ΞΞ {FANIND.lift2 T'}) b) = (orbitS (cpf Q.cs Q.chi) {T' b}).image (Finset.map (F74.RowIso.atomEmb b)) := fun b => by
      have := FANIND.half_eq (𝒯 := {T'}) hF.1 hX b
      rwa [e1, e2] at this
    have hcov := FANIND.hf2_cover (𝒯 := {T'}) hF.1 hX
    have hdis := FANIND.hf2_disj (𝒯 := {T'}) hF.1 hX
    rw [e1] at hcov hdis
    have hiso : ∀ b, F11.SimpIso (induced (orbitS ΞΞ {FANIND.lift2 T'}) (halfAtoms (orbitS ΞΞ {FANIND.lift2 T'}) b)) (orbitS (cpf Q.cs Q.chi) {T' b}) := fun b => by
      rw [hhalf b]; exact F11.Iso.simpIso_symm _ _ (F11.Iso.simpIso_image _ _ (orbitS_isComplex hcxP))
    have hb : ∀ b, (orbitS (cpf Q.cs Q.chi) {T' b}).sup Finset.card ≤ Module.finrank ℝ (LinearMap.ker (tL false g (ang Q j) - 1)) / 2 := fun b => Finset.sup_le fun S hS => by
      have := lin_bound Q (tL_rot g (ang Q j) (Real.pi / 2)) (fun v hv => (hT' b v hv).2) hS
      omega
    obtain ⟨c0, c1, -⟩ := cm_halves _ _ hsph _ _ hcov.ge hdis _ _ (hiso false) (hiso true) (by have := hb false; have := hb true; unfold dim; omega)
    rw [orbitS_singleton] at c0 c1
    cases b
    · exact ⟨F10.isPure_of_isCM _ c0, c0⟩
    · exact ⟨F10.isPure_of_isCM _ c1, c1⟩
  · -- antilinear
    exact (cm_B1 Q hω hk (action_anti Q hω hk he hj (T := T') fun b v hv => hT' b v hv)).1 b

end Lin
end SGX

/-! ### Part SXO -/

namespace SGX
open F1 F16 F74 ROTCM
set_option linter.unusedSectionVars false

section Order
variable {B W B' W' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} [Group W] [Finite W] [Group W'] [Finite W']
  (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')

theorem order_aux (d : B ≃ B') {x : W'} {y : W}
    (h : ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs' x (Finsupp.mapDomain d v) = Finsupp.mapDomain d (F16.CoxeterSystem.geometricRepresentation cs y v)) :
    orderOf x = orderOf y := by
  have hpow : ∀ n : ℕ, ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs' (x ^ n) (Finsupp.mapDomain d v) = Finsupp.mapDomain d (F16.CoxeterSystem.geometricRepresentation cs (y ^ n) v) := by
    intro n
    induction n with
    | zero => intro v; rw [pow_zero, pow_zero, map_one, map_one]; rfl
    | succ n ih => intro v; rw [pow_succ, pow_succ, rmul, rmul, h, ih]
  have hsurj : ∀ v' : B' →₀ ℝ, ∃ v, Finsupp.mapDomain d v = v' := fun v' => ⟨Finsupp.mapDomain d.symm v', by rw [← Finsupp.mapDomain_comp]; simp⟩
  refine orderOf_eq_orderOf_iff.2 fun n => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => Finsupp.mapDomain_injective d.injective ?_)
    rw [← hpow, h1, map_one, map_one]; rfl
  · refine F16.Glue.geometricRepresentation_injective cs' (LinearMap.ext fun v' => ?_)
    obtain ⟨v, rfl⟩ := hsurj v'
    rw [hpow, h1, map_one, map_one]; rfl

theorem order_iso (d : B ≃ B') (hM : ∀ i j, M' (d i) (d j) = M i j) {e : Bool} (hc : ∀ i, χ'.colour (d i) = xor (χ.colour i) e) : χ'.order = χ.order := by
  have key : ∀ (b : Bool) (v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod (xor b e)) (Finsupp.mapDomain d v) =
      Finsupp.mapDomain d (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) := by
    intro b v
    rw [F44.Bridge.prod_apply, F44.Bridge.prod_apply]
    change _ = Finsupp.lmapDomain ℝ ℝ d _
    rw [map_sub, map_sum]
    congr 1
    symm
    refine Finset.sum_equiv d (fun i => ?_) fun i _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
      cases χ.colour i <;> cases b <;> cases e <;> simp
    · rw [map_smul, F49.BaseApi.form_mapDomain (M := M') (M' := M) d (fun k l => (hM k l).symm)]
      congr 1
      exact F59.OppAux.mapDomain_simpleRoot d i
  unfold F16.Bicolouring.order
  cases e
  · refine order_aux cs cs' d fun v => ?_
    have h1 := key true
    have h2 := key false
    simp only [Bool.xor_false] at h1 h2
    rw [rmul, rmul, h2, h1]
  · rw [← orderOf_inv (χ.prod true * χ.prod false), mul_inv_rev, inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self cs χ true), inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self cs χ false)]
    refine order_aux cs cs' d fun v => ?_
    have h1 := key true
    have h2 := key false
    simp only [Bool.xor_true, Bool.not_true, Bool.not_false] at h1 h2
    rw [rmul, rmul, h1, h2]
end Order

/-- the angle of `ζ^j`, `ζ = exp(iπ/(h + 2))` -/
noncomputable def an (h j : ℕ) : ℝ := Real.pi * (j : ℝ) / ((h : ℝ) + 2)

theorem tL_app {B : Type} (c : Bool) (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    tL c g φ z = (Real.cos φ • g z.1 - (cond c (-1) 1 * Real.sin φ) • g z.2, Real.sin φ • g z.1 + (cond c (-1) 1 * Real.cos φ) • g z.2) := by
  cases c
  · rw [tL_false, rotL_apply]; simp
  · rw [tL_true, cL_apply]; simp [sub_eq_add_neg]

theorem tL_comp {B : Type} (h : ℕ) (c' c : Bool) (g' g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (j' J : ℕ) :
    ∃ J' : ℕ, J' % 2 = (j' + J) % 2 ∧ ∀ z, tL c' g' (an h j') (tL c g (an h J) z) = tL (xor c' c) (g' * g) (an h J') z := by
  have hh : (h : ℝ) + 2 ≠ 0 := by positivity
  cases c'
  · refine ⟨j' + J, rfl, fun z => ?_⟩
    have e : an h (j' + J) = an h j' + an h J := by unfold an; push_cast; ring
    have hg : ∀ y, (g' * g) y = g' (g y) := fun _ => rfl
    rw [tL_app, tL_app, tL_app, e, Real.cos_add, Real.sin_add]
    simp only [hg, map_sub, map_add, map_smul, Bool.false_xor, cond_false, one_mul]
    refine Prod.ext ?_ ?_
    · dsimp only; module
    · dsimp only; module
  · refine ⟨j' + (2 * h + 3) * J, by rw [Nat.add_mod, Nat.mul_mod]; have : (2 * h + 3) % 2 = 1 := by omega
                                     rw [this, one_mul, Nat.mod_mod, ← Nat.add_mod], fun z => ?_⟩
    have e : an h (j' + (2 * h + 3) * J) = (an h j' - an h J) + (J : ℝ) * (2 * Real.pi) := by unfold an; push_cast; field_simp; ring
    have hg : ∀ y, (g' * g) y = g' (g y) := fun _ => rfl
    rw [tL_app, tL_app, tL_app, e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_sub, Real.sin_sub]
    simp only [hg, map_sub, map_add, map_smul, Bool.true_xor, cond_true]
    cases c
    · simp only [Bool.not_false, cond_true, cond_false]
      refine Prod.ext ?_ ?_
      · dsimp only; module
      · dsimp only; module
    · simp only [Bool.not_true, cond_true, cond_false]
      refine Prod.ext ?_ ?_
      · dsimp only; module
      · dsimp only; module

end SGX

/-! ### Part SXP -/

namespace SGX
open F1 F16 F74 F18 ROTCM L85Cyc HXL85CYC PERMCM FANPERM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ
set_option linter.unusedSectionVars false

section Red
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} (D : Blocks cs χ)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- the inclusion of the space `V_i` of the component `i` in `V` -/
noncomputable def Ei (i : Σ a, D.J a) : ((D.Q i.1).B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (D.e i.1 i.2)

/-- the ray in `V ⊗ ℂ` of the vertex `v` of the component `i` on the copy `b` -/
noncomputable def rayD (k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))) (b : Bool) (i : Σ a, D.J a) (v : CPFVtx (D.Q i.1).B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  LinearMap.prodMap (Ei D i) (Ei D i) (xiRay (D.Q i.1).chi (k i.1) ⟨b, v⟩)

/-- `g = u δ`; the diagram automorphism `δ` maps the component `i` to the component `π i` and keeps its colours (`e i = false`) or exchanges them (`e i = true`) -/
def GTyp (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (π : Equiv.Perm (Σ a, D.J a)) (e : (Σ a, D.J a) → Bool) : Prop :=
  ∃ (u : W) (δ : Equiv.Perm B), (∀ s t, M (δ s) (δ t) = M s t) ∧ (∀ s, g (simpleRoot s) = ρ u (simpleRoot (δ s))) ∧
    ∀ (i : Σ a, D.J a) (x : (D.Q i.1).B), (∃ x', δ (D.e i.1 i.2 x) = D.e (π i).1 (π i).2 x') ∧ χ.colour (δ (D.e i.1 i.2 x)) = xor (χ.colour (D.e i.1 i.2 x)) (e i)

theorem Ei_inj (i : Σ a, D.J a) : Function.Injective (Ei D i) := Finsupp.mapDomain_injective fun x y h => by
  have := D.inj i.1 i.2 x i.1 i.2 y h
  simpa using this

theorem Ei_simple (i : Σ a, D.J a) (x : (D.Q i.1).B) : Ei D i (simpleRoot x) = simpleRoot (D.e i.1 i.2 x) := F59.OppAux.mapDomain_simpleRoot _ x

theorem cov' (s : B) : ∃ (i : Σ a, D.J a) (x : (D.Q i.1).B), D.e i.1 i.2 x = s := by
  obtain ⟨a, k, x, h⟩ := D.cov s; exact ⟨⟨a, k⟩, x, h⟩

theorem cmp_uniq {i i' : Σ a, D.J a} {x : (D.Q i.1).B} {x' : (D.Q i'.1).B} (h : D.e i.1 i.2 x = D.e i'.1 i'.2 x') : i = i' := by
  have := D.inj i.1 i.2 x i'.1 i'.2 x' h
  obtain ⟨a, k⟩ := i; obtain ⟨a', k'⟩ := i'
  simp only [Sigma.mk.injEq] at this
  obtain ⟨rfl, h2⟩ := this
  have h3 := eq_of_heq h2
  simp only [Sigma.mk.injEq] at h3
  rw [h3.1]

/-- an element of `W` acts on `V_i` as an element of `W_i` -/
theorem restr (i : Σ a, D.J a) (u : W) : ∃ u' : (D.Q i.1).G, ∀ y, ρ u (Ei D i y) = Ei D i (F16.CoxeterSystem.geometricRepresentation (D.Q i.1).cs u' y) := by
  induction u using cs.simple_induction with
  | simple s =>
    obtain ⟨i', x, rfl⟩ := cov' D s
    by_cases h : i' = i
    · subst h
      refine ⟨(D.Q i'.1).cs.simple x, fun y => ?_⟩
      rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, Ei_simple]
      congr 3
      exact F49.BaseApi.form_mapDomain (M := M) (M' := (D.Q i'.1).M) (D.e i'.1 i'.2) (D.mat i'.1 i'.2) x y
    · refine ⟨1, fun y => ?_⟩
      rw [F16.Glue.geometricRepresentation_simple_apply, map_one]
      have h0 : bf (simpleRoot (D.e i'.1 i'.2 x)) (Ei D i y) = 0 := by
        induction y using Finsupp.induction_linear with
        | zero => rw [map_zero, map_zero]
        | add y y' h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
        | single l c =>
          have : (Finsupp.single l c : (D.Q i.1).B →₀ ℝ) = c • simpleRoot l := by simp [simpleRoot]
          rw [this, map_smul, map_smul, Ei_simple, F16.Glue.geometricForm_simpleRoot_simpleRoot, D.cross i'.1 i'.2 x i.1 i.2 l h]
          simp
      rw [h0, mul_zero, zero_smul, sub_zero]; rfl
  | one => exact ⟨1, fun y => by rw [map_one, map_one]; rfl⟩
  | mul w w' h h' =>
    obtain ⟨u₁, h1⟩ := h
    obtain ⟨u₂, h2⟩ := h'
    exact ⟨u₁ * u₂, fun y => by rw [rmul, rmul, h2, h1]⟩

/-- each isometry that normalises `W` has a type -/
theorem gtyp_exists {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} (hiso : ∀ x y, bf (g x) (g y) = bf x y) (hnor : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)) :
    ∃ π e, GTyp D g π e := by
  classical
  obtain ⟨u, δ, hδ, hg⟩ := normal_form cs hiso hnor
  have hne : ∀ i : Σ a, D.J a, Nonempty (D.Q i.1).B := fun i => (D.Q i.1).irr.1
  have hadj : ∀ (i : Σ a, D.J a) (x y : (D.Q i.1).B), (F16.coxeterGraph (D.Q i.1).M).Adj x y → (F16.coxeterGraph M).Adj (δ (D.e i.1 i.2 x)) (δ (D.e i.1 i.2 y)) := by
    intro i x y h
    obtain ⟨h1, h2⟩ := (adj_iff x y).1 h
    refine (adj_iff _ _).2 ⟨fun h' => h1 ?_, by rw [hδ, ← D.mat]; exact h2⟩
    have := D.inj i.1 i.2 x i.1 i.2 y (δ.injective h')
    simpa using this
  -- the component of the image of the component `i`
  have hcomp : ∀ i : Σ a, D.J a, ∃ i' : Σ a, D.J a, ∀ x, ∃ x', δ (D.e i.1 i.2 x) = D.e i'.1 i'.2 x' := by
    intro i
    obtain ⟨x₀⟩ := hne i
    obtain ⟨i', x', h0⟩ := cov' D (δ (D.e i.1 i.2 x₀))
    refine ⟨i', fun x => ?_⟩
    have h := (SimpleGraph.reachable_iff_reflTransGen x₀ x).1 ((D.Q i.1).irr.2.preconnected x₀ x)
    induction h with
    | refl => exact ⟨x', h0.symm⟩
    | @tail a b _ h2 ih =>
      obtain ⟨a', ha⟩ := ih
      obtain ⟨i'', b', hb⟩ := cov' D (δ (D.e i.1 i.2 b))
      by_cases h3 : i' = i''
      · subst h3; exact ⟨b', hb.symm⟩
      · exfalso
        have h4 := ((adj_iff _ _).1 (hadj i a b h2)).2
        rw [ha, ← hb] at h4
        exact h4 (D.cross i'.1 i'.2 a' i''.1 i''.2 b' h3)
  choose p hp using hcomp
  have hpsurj : Function.Surjective p := by
    intro i'
    obtain ⟨x'⟩ := hne i'
    obtain ⟨i, x, h⟩ := cov' D (δ.symm (D.e i'.1 i'.2 x'))
    obtain ⟨x'', h2⟩ := hp i x
    rw [h, δ.apply_symm_apply] at h2
    exact ⟨i, (cmp_uniq D h2).symm⟩
  have hcol : ∀ i : Σ a, D.J a, ∃ e : Bool, ∀ x, χ.colour (δ (D.e i.1 i.2 x)) = xor (χ.colour (D.e i.1 i.2 x)) e := by
    intro i
    obtain ⟨x₀⟩ := hne i
    refine ⟨xor (χ.colour (D.e i.1 i.2 x₀)) (χ.colour (δ (D.e i.1 i.2 x₀))), fun x => ?_⟩
    have h := (SimpleGraph.reachable_iff_reflTransGen x₀ x).1 ((D.Q i.1).irr.2.preconnected x₀ x)
    induction h with
    | refl => cases χ.colour (D.e i.1 i.2 x₀) <;> cases χ.colour (δ (D.e i.1 i.2 x₀)) <;> rfl
    | @tail a b _ h2 ih =>
      have h3 := F16.Glue.colour_ne_of_adj (D.Q i.1).chi h2
      rw [D.col i.1 i.2, D.col i.1 i.2] at h3
      have h5 := F16.Glue.colour_ne_of_adj χ (hadj i a b h2)
      cases h6 : χ.colour (D.e i.1 i.2 a) <;> cases h7 : χ.colour (D.e i.1 i.2 b) <;> cases h8 : χ.colour (δ (D.e i.1 i.2 a)) <;> cases h9 : χ.colour (δ (D.e i.1 i.2 b)) <;> simp_all
  choose e he using hcol
  exact ⟨Equiv.ofBijective p (Finite.surjective_iff_bijective.1 hpsurj), e, u, δ, hδ, hg, fun i x => ⟨hp i x, he i x⟩⟩

/-- the components `i` and `π i` have the same Coxeter number -/
theorem gtyp_order {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {π : Equiv.Perm (Σ a, D.J a)} {e : (Σ a, D.J a) → Bool} (h : GTyp D g π e) (i : Σ a, D.J a) :
    (D.Q (π i).1).chi.order = (D.Q i.1).chi.order := by
  obtain ⟨u, δ, hδ, hg, hx⟩ := h
  choose d hd using fun x => (hx i x).1
  have hinj : Function.Injective d := fun x y h => by
    have h1 := hd x
    rw [h, ← hd y] at h1
    have := D.inj i.1 i.2 x i.1 i.2 y (δ.injective h1)
    simpa using this
  have hsurj : Function.Surjective d := fun x' => by
    obtain ⟨l, x, hl⟩ := cov' D (δ.symm (D.e (π i).1 (π i).2 x'))
    obtain ⟨y, hy⟩ := (hx l x).1
    rw [hl, δ.apply_symm_apply] at hy
    have h2 : i = l := π.injective (cmp_uniq D hy)
    subst h2
    refine ⟨x, ?_⟩
    have h1 := hd x
    rw [hl, δ.apply_symm_apply] at h1
    have := D.inj _ _ _ _ _ _ h1
    simpa using this.symm
  refine order_iso (D.Q i.1).cs (D.Q i.1).chi (D.Q (π i).1).cs (D.Q (π i).1).chi (Equiv.ofBijective d ⟨hinj, hsurj⟩) (fun x y => ?_) (e := e i) (fun x => ?_)
  · change (D.Q (π i).1).M (d x) (d y) = _
    rw [D.mat (π i).1 (π i).2, ← hd, ← hd, hδ, ← D.mat]
  · change (D.Q (π i).1).chi.colour (d x) = _
    rw [D.col (π i).1 (π i).2, ← hd, (hx i x).2, ← D.col]

/-- `T` acts on the copy `b` of the doubled fan as the map that is `z ↦ ζ_i^(j i) g z` (`c i = false`) or `z ↦ ζ_i^(j i) g conj(z)` (`c i = true`) on the part
`V_i ⊗ ℂ` of the component `i`, `ζ_i = exp(iπ/(h_i + 2))` -/
def IsGam (k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))) (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (π : Equiv.Perm (Σ a, D.J a)) (c : (Σ a, D.J a) → Bool)
    (j : (Σ a, D.J a) → ℕ) (b : Bool) (T : CPFVtx B → CPFVtx B) : Prop :=
  ∀ i : Σ a, D.J a, ∀ v ∈ verts (cpf (D.Q i.1).cs (D.Q i.1).chi), ∃ v' ∈ verts (cpf (D.Q (π i).1).cs (D.Q (π i).1).chi), T (D.emb i.1 i.2 v) = D.emb (π i).1 (π i).2 v' ∧
    rayD D k b (π i) v' = tL (c i) g (an (D.Q i.1).chi.order (j i)) (rayD D k b i v)

theorem tL_one {B : Type} (h : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : tL false (1 : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (an h 0) z = z := by
  rw [tL_app]; unfold an
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, cond_false, one_mul, sub_zero, zero_add]
  rfl

/-- the powers of `T` along a cycle -/
theorem iter {k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))} {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {π : Equiv.Perm (Σ a, D.J a)} {e c : (Σ a, D.J a) → Bool}
    {j : (Σ a, D.J a) → ℕ} {b : Bool} {T : CPFVtx B → CPFVtx B} (hnor : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)) (hG : GTyp D g π e) {u : W} {δ : Equiv.Perm B}
    (hg : ∀ s, g (simpleRoot s) = ρ u (simpleRoot (δ s)))
    (hx : ∀ (i : Σ a, D.J a) (x : (D.Q i.1).B), (∃ x', δ (D.e i.1 i.2 x) = D.e (π i).1 (π i).2 x') ∧ χ.colour (δ (D.e i.1 i.2 x)) = xor (χ.colour (D.e i.1 i.2 x)) (e i))
    (hj : ∀ i, j i % 2 = (e i).toNat) (hT : IsGam D k g π c j b T) (i : Σ a, D.J a) (n : ℕ) :
    ∃ (E C : Bool) (J : ℕ) (u' : W), J % 2 = E.toNat ∧ (∀ s, (g ^ n) (simpleRoot s) = ρ u' (simpleRoot ((δ ^ n) s))) ∧
      (∀ x : (D.Q i.1).B, (∃ x', (δ ^ n) (D.e i.1 i.2 x) = D.e ((π ^ n) i).1 ((π ^ n) i).2 x') ∧ χ.colour ((δ ^ n) (D.e i.1 i.2 x)) = xor (χ.colour (D.e i.1 i.2 x)) E) ∧
      (D.Q ((π ^ n) i).1).chi.order = (D.Q i.1).chi.order ∧
      ∀ v ∈ verts (cpf (D.Q i.1).cs (D.Q i.1).chi), ∃ v' ∈ verts (cpf (D.Q ((π ^ n) i).1).cs (D.Q ((π ^ n) i).1).chi), T^[n] (D.emb i.1 i.2 v) = D.emb ((π ^ n) i).1 ((π ^ n) i).2 v' ∧
        rayD D k b ((π ^ n) i) v' = tL C (g ^ n) (an (D.Q i.1).chi.order J) (rayD D k b i v) := by
  induction n with
  | zero =>
    refine ⟨false, false, 0, 1, rfl, fun s => by rw [map_one]; rfl, fun x => ⟨⟨x, rfl⟩, by simp⟩, rfl, fun v hv => ⟨v, hv, rfl, ?_⟩⟩
    rw [pow_zero g, tL_one]; rfl
  | succ n ih =>
    obtain ⟨E, C, J, u', h1, h2, h3, h4, h5⟩ := ih
    set i' := (π ^ n) i with hi'
    have hπ : (π ^ (n + 1)) i = π i' := by rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨J', h6, h7⟩ := tL_comp (B := B) (D.Q i.1).chi.order (c i') C g (g ^ n) (j i') J
    obtain ⟨w', hw'⟩ := hnor u'
    rw [hπ]
    refine ⟨xor E (e i'), xor (c i') C, J', w' * u, ?_, fun s => ?_, fun x => ?_, ?_, fun v hv => ?_⟩
    · rw [h6, Nat.add_mod, hj, h1]; cases E <;> cases e i' <;> rfl
    · rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, rmul, ← hg, ← hw', ← h2]; rfl
    · obtain ⟨⟨x', h8⟩, h9⟩ := h3 x
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨h10, h11⟩ := hx i' x'
      refine ⟨by rw [h8]; exact h10, ?_⟩
      rw [h8, h11, ← h8, h9]
      cases χ.colour (D.e i.1 i.2 x) <;> cases E <;> cases e i' <;> rfl
    · rw [gtyp_order D hG i', h4]
    · obtain ⟨v', hv', h8, h9⟩ := h5 v hv
      obtain ⟨v'', hv'', h10, h11⟩ := hT i' v' hv'
      refine ⟨v'', hv'', by rw [Function.iterate_succ_apply', h8, h10], ?_⟩
      rw [h11, h9, h4, h7, pow_succ']

/-- the return map on one component is Cohen-Macaulay -/
theorem ret_cm {k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))} (hk : ∀ a, IsDecoration (D.Q a).cs (D.Q a).chi (k a)) {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)}
    {π : Equiv.Perm (Σ a, D.J a)} {e c : (Σ a, D.J a) → Bool} {j : (Σ a, D.J a) → ℕ} {b : Bool} {T : CPFVtx B → CPFVtx B}
    (hnor : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)) (hG : GTyp D g π e) (hj : ∀ i, j i % 2 = (e i).toNat) (hT : IsGam D k g π c j b T) (i : Σ a, D.J a) (r : ℕ)
    (hr : (π ^ r) i = i) : IsCM (orbitC (ovr (cpf cs χ) (comp D) {some i}) (T^[r])) := by
  classical
  obtain ⟨u, δ, hδ, hg, hx⟩ := id hG
  obtain ⟨E, C, J, u', h1, h2, h3, -, h5⟩ := iter D hnor hG hg hx hj hT i r
  rw [hr] at h3 h5
  choose d hd using fun x => (h3 x).1
  have hinj : Function.Injective d := fun x y h => by
    have h6 := hd x
    rw [h, ← hd y] at h6
    have := D.inj i.1 i.2 x i.1 i.2 y ((δ ^ r).injective h6)
    simpa using this
  set d' : Equiv.Perm (D.Q i.1).B := Equiv.ofBijective d (Finite.injective_iff_bijective.1 hinj) with hd'
  have hdd : ∀ x, d' x = d x := fun _ => rfl
  have hδr : ∀ n : ℕ, ∀ s t, M ((δ ^ n) s) ((δ ^ n) t) = M s t := by
    intro n
    induction n with
    | zero => exact fun s t => rfl
    | succ n ih => intro s t; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hδ, ih]
  obtain ⟨ui, hui⟩ := restr D i u'
  -- the restriction of `g ^ r` to `V_i`
  let G : ((D.Q i.1).B →₀ ℝ) →ₗ[ℝ] ((D.Q i.1).B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation (D.Q i.1).cs ui ∘ₗ dg d'
  have hGinj : Function.Injective G := fun x y h => dg_inj d' (rho_inj (D.Q i.1).cs ui h)
  let gi : ((D.Q i.1).B →₀ ℝ) ≃ₗ[ℝ] ((D.Q i.1).B →₀ ℝ) := LinearEquiv.ofInjectiveEndo G hGinj
  have hgi : ∀ y, gi y = F16.CoxeterSystem.geometricRepresentation (D.Q i.1).cs ui (dg d' y) := fun _ => rfl
  have hres : ∀ y, (g ^ r) (Ei D i y) = Ei D i (gi y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => rw [map_add, map_add, h, h', map_add, map_add]
    | single l t =>
      have : (Finsupp.single l t : (D.Q i.1).B →₀ ℝ) = t • simpleRoot l := by simp [simpleRoot]
      rw [this, map_smul, map_smul, map_smul, map_smul, Ei_simple, h2, hd, ← Ei_simple, hui, hgi, dg_simple, hdd]
  have hTyp : Typ (D.Q i.1) gi E := by
    refine ⟨ui, d', fun x y => ?_, fun x => ?_, fun x => by rw [hgi, dg_simple]⟩
    · rw [hdd, hdd, D.mat i.1 i.2, ← hd, ← hd, hδr, ← D.mat]
    · rw [hdd, D.col i.1 i.2, ← hd, (h3 x).2, ← D.col]
  -- the return map
  choose! Ti hTi1 hTi2 hTi3 using h5
  have hpinj : ∀ z z', LinearMap.prodMap (Ei D i) (Ei D i) z = LinearMap.prodMap (Ei D i) (Ei D i) z' → z = z' := fun z z' h =>
    Prod.ext (Ei_inj D i (congrArg Prod.fst h)) (Ei_inj D i (congrArg Prod.snd h))
  have hact : IsAct (D.Q i.1) (k i.1) C gi J b Ti := fun v hv => by
    refine ⟨hTi1 v hv, hpinj _ _ ?_⟩
    have h6 := hTi3 v hv
    unfold rayD at h6
    rw [h6, tL_app, tL_app]
    refine Prod.ext ?_ ?_
    · change Real.cos _ • (g ^ r) (Ei D i _) - _ • (g ^ r) (Ei D i _) = Ei D i (Real.cos _ • gi _ - _ • gi _)
      rw [hres, hres, map_sub, map_smul, map_smul]; rfl
    · change Real.sin _ • (g ^ r) (Ei D i _) + _ • (g ^ r) (Ei D i _) = Ei D i (Real.sin _ • gi _ + _ • gi _)
      rw [hres, hres, map_add, map_smul, map_smul]; rfl
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights (D.Q i.1).cs
  have hcm := (act_cm (D.Q i.1) hω (hk i.1) hTyp h1 hact).2
  rw [ovr_one]
  refine cm_orbit_image _ Ti _ (em D i) {x | x ∈ verts (cp D i)} (fun s hs v hv => vert_of' _ _ hs hv) (fun s hs v hv => hTi1 v (vert_of' _ _ hs hv)) ?_
    (fun s hs v hv => hTi2 v (vert_of' _ _ hs hv)) hcm
  intro x hx y hy h
  have := (data D).2.2.1 i x hx i y hy h
  simpa using this

theorem cm_B2 {k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))} (hk : ∀ a, IsDecoration (D.Q a).cs (D.Q a).chi (k a)) {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)}
    {π : Equiv.Perm (Σ a, D.J a)} {e c : (Σ a, D.J a) → Bool} {j : (Σ a, D.J a) → ℕ} {b : Bool} {T : CPFVtx B → CPFVtx B}
    (hnor : ∀ w : W, ∃ w' : W, ∀ y, g (ρ w y) = ρ w' (g y)) (hG : GTyp D g π e) (hj : ∀ i, j i % 2 = (e i).toNat)
    (hB : Set.BijOn T ↑(verts (cpf cs χ)) ↑(verts (cpf cs χ))) (hF : ∀ s ⊆ verts (cpf cs χ), (s ∈ cpf cs χ ↔ s.image T ∈ cpf cs χ)) (hT : IsGam D k g π c j b T) :
    IsPure (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T) := by
  have hS := setupT D (π := π) hB hF (fun i v hv => by obtain ⟨v', h1, h2, -⟩ := hT i v hv; exact ⟨v', h1, h2⟩)
  suffices h : IsCM (orbitC (cpf cs χ) T) from ⟨F10.isPure_of_isCM _ h, h⟩
  refine cm_all hS fun i r hr hi hd => ?_
  cases i with
  | none =>
    have : ovr (cpf cs χ) (comp D) {none} = {∅} := by
      ext s
      rw [mem_ovr, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, h⟩
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨j, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
        have := h _ hv
        rw [comp_em D j hx] at this
        simp at this
      · rintro rfl; exact ⟨(F16.CpfApi.cpf_isComplex _ _).1, by simp⟩
    rw [this]; exact cm_empty _
  | some i =>
    exact ret_cm D hk hnor hG hj hT i r (by rw [opt_pow] at hi; exact Option.some_injective _ hi)

end Red
end SGX

/-! ### Part SXU -/

namespace SGX
open F1 F16 F74 F18 ROTCM L85Cyc

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
set_option linter.unusedSectionVars false

/-- each isometry that normalises an irreducible group has a type -/
theorem typ_exists (Q : CoxFactor) {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} (hiso : ∀ x y, F16.CoxeterMatrix.geometricForm Q.M (g x) (g y) = F16.CoxeterMatrix.geometricForm Q.M x y)
    (hnor : ∀ w : Q.G, ∃ w' : Q.G, ∀ y, g (F16.CoxeterSystem.geometricRepresentation Q.cs w y) = F16.CoxeterSystem.geometricRepresentation Q.cs w' (g y)) : ∃ e, Typ Q g e := by
  obtain ⟨u, δ, hδ, hg⟩ := normal_form Q.cs hiso hnor
  obtain ⟨e, he⟩ := colour_type Q.cs Q.irr Q.chi δ hδ
  exact ⟨e, u, δ, hδ, he, hg⟩

theorem fix_dim {B : Type} [Fintype B] (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (cL g φ - 1)) = Module.finrank ℝ (LinearMap.ker ((g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - 1)) := by
  have hcs := Real.sin_sq_add_cos_sq (φ / 2)
  have hc : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have := Real.cos_sq' (φ / 2); have h2 := Real.cos_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at h2; rw [h2]; linarith
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  set c := Real.cos (φ / 2) with hcd
  set s := Real.sin (φ / 2) with hsd
  have memT : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), z ∈ LinearMap.ker (cL g φ - 1) ↔ cL g φ z = z := fun z => by rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have memg : ∀ v : B →₀ ℝ, v ∈ LinearMap.ker ((g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - 1) ↔ g (g v) = v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  -- the two components of a fixed vector in the rotated coordinates
  have key : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), cL g φ z = z → g (c • z.1 + s • z.2) = c • z.1 + s • z.2 ∧ g (c • z.2 - s • z.1) = -(c • z.2 - s • z.1) := by
    intro z hz
    rw [cL_apply] at hz
    have h1 : Real.cos φ • g z.1 + Real.sin φ • g z.2 = z.1 := by have := congrArg Prod.fst hz; simpa using this
    have h2 : Real.sin φ • g z.1 - Real.cos φ • g z.2 = z.2 := by have := congrArg Prod.snd hz; simpa [sub_eq_add_neg] using this
    have e1 : c • z.1 + s • z.2 = (c * Real.cos φ + s * Real.sin φ) • g z.1 + (c * Real.sin φ - s * Real.cos φ) • g z.2 := by
      have h := congrArg₂ (fun p q : B →₀ ℝ => c • p + s • q) h1.symm h2.symm
      refine h.trans ?_; module
    have e2 : c • z.2 - s • z.1 = (c * Real.sin φ - s * Real.cos φ) • g z.1 - (c * Real.cos φ + s * Real.sin φ) • g z.2 := by
      have h := congrArg₂ (fun p q : B →₀ ℝ => c • q - s • p) h1.symm h2.symm
      refine h.trans ?_; module
    have a1 : c * Real.cos φ + s * Real.sin φ = c := by rw [hc, hs]; linear_combination c * hcs
    have a2 : c * Real.sin φ - s * Real.cos φ = s := by rw [hc, hs]; linear_combination s * hcs
    rw [a1, a2] at e1 e2
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [e1]
      rw [map_add, map_smul, map_smul]
    · conv_rhs => rw [e2]
      rw [map_sub, map_smul, map_smul]; abel
  refine le_antisymm ?_ ?_
  · let P : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := (c • LinearMap.fst ℝ _ _ + s • LinearMap.snd ℝ _ _) + (c • LinearMap.snd ℝ _ _ - s • LinearMap.fst ℝ _ _)
    have hP : ∀ z, P z = (c • z.1 + s • z.2) + (c • z.2 - s • z.1) := fun _ => rfl
    refine LinearMap.finrank_le_finrank_of_injective (f := P.restrict (p := LinearMap.ker (cL g φ - 1)) (q := LinearMap.ker ((g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - 1)) fun z hz => ?_) ?_
    · obtain ⟨h1, h2⟩ := key z ((memT z).1 hz)
      rw [memg, hP, map_add, h1, h2, map_add, map_neg, h1, h2, neg_neg]
    · rw [injective_iff_map_eq_zero]
      rintro ⟨z, hz⟩ h
      have h0 : P z = 0 := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := key z ((memT z).1 hz)
      rw [hP] at h0
      have h3 := congrArg g h0
      rw [map_add, h1, h2, map_zero] at h3
      set x' := c • z.1 + s • z.2 with hx
      set y' := c • z.2 - s • z.1 with hy
      have hx0 : x' = 0 := by
        have : (2 : ℝ) • x' = 0 := by rw [two_smul]; calc x' + x' = (x' + y') + (x' + -y') := by abel
                                                       _ = 0 := by rw [h0, h3, add_zero]
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      have hy0 : y' = 0 := by rw [hx0, zero_add] at h0; exact h0
      have z1 : z.1 = c • x' - s • y' := by
        rw [hx, hy]
        have : c • (c • z.1 + s • z.2) - s • (c • z.2 - s • z.1) = (s ^ 2 + c ^ 2) • z.1 := by module
        rw [this, hcs, one_smul]
      have z2 : z.2 = s • x' + c • y' := by
        rw [hx, hy]
        have : s • (c • z.1 + s • z.2) + c • (c • z.2 - s • z.1) = (s ^ 2 + c ^ 2) • z.2 := by module
        rw [this, hcs, one_smul]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change z.1 = 0; rw [z1, hx0, hy0]; simp
      · change z.2 = 0; rw [z2, hx0, hy0]; simp
  · let G : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := g
    let X : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id + G
    let Y : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - G
    let P : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) := (c • X - s • Y).prod (s • X + c • Y)
    have hP : ∀ v, P v = (c • (v + g v) - s • (v - g v), s • (v + g v) + c • (v - g v)) := fun _ => rfl
    refine LinearMap.finrank_le_finrank_of_injective (f := P.restrict (q := LinearMap.ker (cL g φ - 1)) (p := LinearMap.ker ((g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ₗ (g : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - 1)) fun v hv => ?_) ?_
    · have h1 := (memg v).1 hv
      rw [memT, hP, cL_apply]
      have a1 : c * Real.cos φ + s * Real.sin φ = c := by rw [hc, hs]; linear_combination c * hcs
      have a2 : c * Real.sin φ - s * Real.cos φ = s := by rw [hc, hs]; linear_combination s * hcs
      refine Prod.ext ?_ ?_
      · simp only [map_sub, map_add, map_smul, h1]
        calc _ = (c * Real.cos φ + s * Real.sin φ) • (v + g v) - (c * Real.sin φ - s * Real.cos φ) • (v - g v) := by module
          _ = _ := by rw [a1, a2]
      · simp only [map_sub, map_add, map_smul, h1]
        calc _ = (c * Real.sin φ - s * Real.cos φ) • (v + g v) + (c * Real.cos φ + s * Real.sin φ) • (v - g v) := by module
          _ = _ := by rw [a1, a2]
    · rw [injective_iff_map_eq_zero]
      rintro ⟨v, hv⟩ h
      have h0 : P v = 0 := congrArg Subtype.val h
      rw [hP] at h0
      have e1 : c • (v + g v) - s • (v - g v) = 0 := congrArg Prod.fst h0
      have e2 : s • (v + g v) + c • (v - g v) = 0 := congrArg Prod.snd h0
      have : (2 : ℝ) • v = 0 := by
        calc (2 : ℝ) • v = (s ^ 2 + c ^ 2) • ((2 : ℝ) • v) := by rw [hcs, one_smul]
          _ = (c + s) • (c • (v + g v) - s • (v - g v)) + (s - c) • (s • (v + g v) + c • (v - g v)) + ((2 * c * c) • (v - g v) + 0 • v - (2 * c * c) • (v - g v)) + ((s ^ 2 + c ^ 2) • ((2 : ℝ) • v) - (c + s) • (c • (v + g v) - s • (v - g v)) - (s - c) • (s • (v + g v) + c • (v - g v))) := by module
          _ = 0 := by
            rw [e1, e2]
            have f1 : v + g v = 0 := by
              have : (s ^ 2 + c ^ 2) • (v + g v) = c • (c • (v + g v) - s • (v - g v)) + s • (s • (v + g v) + c • (v - g v)) := by module
              rw [hcs, one_smul, e1, e2, smul_zero, smul_zero, add_zero] at this; exact this
            have f2 : v - g v = 0 := by
              have : (s ^ 2 + c ^ 2) • (v - g v) = c • (s • (v + g v) + c • (v - g v)) - s • (c • (v + g v) - s • (v - g v)) := by module
              rw [hcs, one_smul, e1, e2, smul_zero, smul_zero, sub_zero] at this; exact this
            have f3 : (2 : ℝ) • v = (v + g v) + (v - g v) := by module
            rw [f3, f1, f2]; simp
      exact Subtype.ext ((smul_eq_zero.1 this).resolve_left two_ne_zero)

/-- the number of the vertices of a face of the orbit complex that lie on the copy `b` -/
noncomputable def cntc {B : Type} (b : Bool) (T : Finset (AtomOf (XiVtx B))) : ℕ := by
  classical exact (T.filter fun A => ∀ v ∈ A.val, v.half = b).card

/-- each vertex of the orbit complex lies on one copy -/
theorem cntc_true (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    (T : Bool → CPFVtx Q.B → CPFVtx Q.B) {F : Finset (AtomOf (XiVtx Q.B))} (hF : F ∈ orbitS (Xi Q.cs Q.chi ω k) {FANIND.lift2 T}) : cntc false F + cntc true F = F.card := by
  classical
  have hF0 := (fan Q hω hk).1
  have hX := halves Q hω hk
  have e1 : (FANIND.lift2 '' {T} : Set (XiVtx Q.B → XiVtx Q.B)) = {FANIND.lift2 T} := Set.image_singleton
  have hcov := FANIND.hf2_cover (𝒯 := {T}) hF0 hX
  have hdis := FANIND.hf2_disj (𝒯 := {T}) hF0 hX
  rw [e1] at hcov hdis
  have hv : F ⊆ verts (orbitS (Xi Q.cs Q.chi ω k) {FANIND.lift2 T}) := fun A hA =>
    Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨F, hF, hA⟩, (orbitS_isComplex hF0).2 F hF {A} (Finset.singleton_subset_iff.2 hA)⟩
  have h1 : F.filter (fun A => ∀ v ∈ A.val, v.half = true) = F.filter fun A => ¬ ∀ v ∈ A.val, v.half = false := by
    refine Finset.filter_congr fun A hA => ⟨fun h h' => ?_, fun h => ?_⟩
    · exact Finset.disjoint_left.1 hdis (Finset.mem_filter.2 ⟨hv hA, h'⟩) (Finset.mem_filter.2 ⟨hv hA, h⟩)
    · have h2 := hv hA
      rw [← hcov] at h2
      rcases Finset.mem_union.1 h2 with h3 | h3
      · exact absurd (Finset.mem_filter.1 h3).2 h
      · exact (Finset.mem_filter.1 h3).2
  unfold cntc
  rw [h1]
  exact Finset.card_filter_add_card_filter_not _

/-- the fixed fan: the orbit complex on the doubled fan, with the orbit sums as rays, is a complete simplicial fan in the space of the fixed vectors of the map -/
theorem fixed_fan (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    {τ : XiVtx Q.B → XiVtx Q.B} {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {φ : ℝ} (hτ : IsAntiMap Q.cs Q.chi ω k τ g φ) :
    IsCompleteFan (LinearMap.ker (cL g φ - 1)) (orbitSum (xiRay Q.chi k)) (orbitC (Xi Q.cs Q.chi ω k) τ) := by
  have h := ROTCM.traceS (fan Q hω hk) {(τ, cL g φ)} (by rintro p rfl; exact hτ.ray) (by rintro p rfl; exact hτ.face)
  rw [Set.image_singleton, Set.image_singleton, orbitS_singleton] at h
  have e : (⊤ ⊓ ⨅ σ ∈ ({cL g φ} : Set _), LinearMap.ker (σ - 1)) = LinearMap.ker (cL g φ - 1) := by simp
  rwa [e] at h

/-- `g` an isometry of `V` that normalises `W`. Then `g = u δ` has a type `e`. For each type `e` and each
exponent `j` with the parity of `e`, the map `z ↦ ζ^j g conj(z)`, `ζ = exp(iπ/(h + 2))`, has an action `T` on the vertices of the two copies of `CPF(W)`; and
for each such action: (i) it maps faces of `CPF(W)` to faces, and its orbit complex on the doubled fan, with the orbit sums as rays, is a complete simplicial fan (the fixed fan) in the space of the
vectors `z` with `ζ^j g conj(z) = z`; all facets of this complex (the maximal cones of the fixed fan) have the same number of vertices on the first copy, and the same number on the second copy; both orbit complexes on `CPF(W)` are pure and Cohen-Macaulay over `ℤ`, the
number of (ii) on the copy `b` is `dim K_b + 1`, and `(dim K₁ + 1) + (dim K₂ + 1) = dim ker(g² - 1)`. -/
def SIGNEXT_IRR : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2)), IsDecoration Q.cs Q.chi k →
    ∀ g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ), (∀ x y, F16.CoxeterMatrix.geometricForm Q.M (g x) (g y) = F16.CoxeterMatrix.geometricForm Q.M x y) →
    (∀ w : Q.G, ∃ w' : Q.G, ∀ y, g (F16.CoxeterSystem.geometricRepresentation Q.cs w y) = F16.CoxeterSystem.geometricRepresentation Q.cs w' (g y)) →
    (∃ e, Typ Q g e) ∧ ∀ e, Typ Q g e → ∀ j : ℕ, j % 2 = e.toNat →
      (∃ T, IsActionOf Q ω k g j T) ∧ ∀ T, IsActionOf Q ω k g j T →
        (∀ b, ∀ s ∈ cpf Q.cs Q.chi, s.image (T b) ∈ cpf Q.cs Q.chi) ∧
        IsCompleteFan (LinearMap.ker (cL g (ang Q j) - 1)) (orbitSum (xiRay Q.chi k)) (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 T)) ∧
        (∀ F ∈ facets (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 T)), ∀ G ∈ facets (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 T)), ∀ b, cntc b F = cntc b G) ∧
        (∀ b, IsPure (orbitC (cpf Q.cs Q.chi) (T b)) ∧ IsCM (orbitC (cpf Q.cs Q.chi) (T b))) ∧
        (∀ F ∈ facets (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 T)), ∀ b, (cntc b F : ℤ) = dim (orbitC (cpf Q.cs Q.chi) (T b)) + 1) ∧
        (dim (orbitC (cpf Q.cs Q.chi) (T false)) + 1) + (dim (orbitC (cpf Q.cs Q.chi) (T true)) + 1) =
          (Module.finrank ℝ (LinearMap.ker ((g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ∘ₗ (g : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) - 1)) : ℤ)

theorem unitProof_SIGNEXT_IRR : SIGNEXT_IRR := by
  intro Q ω hω k hk g hiso hnor
  refine ⟨typ_exists Q hiso hnor, fun e he j hj => ⟨action_exists Q hω hk he hj, fun T hT => ?_⟩⟩
  have hτ := action_anti Q hω hk he hj hT
  obtain ⟨h1, h2, h3⟩ := cm_B1 Q hω hk hτ
  have h4 : ∀ F ∈ facets (orbitC (Xi Q.cs Q.chi ω k) (FANIND.lift2 T)), ∀ b, (cntc b F : ℤ) = dim (orbitC (cpf Q.cs Q.chi) (T b)) + 1 := by
    intro F hF b
    rw [← orbitS_singleton] at hF
    obtain ⟨-, h5, h6⟩ := h3 F hF
    have h7 := cntc_true Q hω hk T (mem_fc.1 hF).1
    have h8 : cntc false F = cnt1 F := rfl
    cases b
    · rw [h8]; exact h5
    · omega
  refine ⟨fun b s hs => ?_, fixed_fan Q hω hk hτ, fun F hF G hG b => ?_, h1, h4, by rw [h2, fix_dim]⟩
  · refine (halves Q hω hk b _).1 ?_
    have h2 := hτ.face _ ((halves Q hω hk b s).2 hs)
    rw [Finset.image_image] at h2 ⊢
    exact h2
  · have h5 := h4 F hF b
    have h6 := h4 G hG b
    omega

end SGX

/-! ### Part SXV -/

namespace SGX
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANPAIRS L90SPH
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false

section
variable {B W B' W' : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
  [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (hM' : IsIrreducible M')
  (d : B ≃ B') (hdM : ∀ i j, M' (d i) (d j) = M i j)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "ρ'" => F16.CoxeterSystem.geometricRepresentation cs'

/-- a map of the labels of one system to the labels of another one that moves the time by `e` and the weight vectors by `s0 D` -/
structure Shift2 (e : ℤ) (lam : (B →₀ ℝ) → (B' →₀ ℝ)) (w : (B →₀ ℝ) → ℤ) (D : (B →₀ ℝ) →ₗ[ℝ] (B' →₀ ℝ)) (s0 : W') : Prop where
  ord : χ'.order = χ.order
  mem : ∀ a ∈ aPos cs, lam a ∈ aPos cs'
  inj : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, lam a = lam b → a = b
  lev : ∀ a ∈ aPos cs, (levIdx χ' (lam a) : ℤ) + w a * ((χ.order : ℤ) + 2) = levIdx χ a + e
  vec : ∀ a ∈ aPos cs, lft χ' (w a) (xv χ' (lam a)) = ρ' s0 (D (xv χ a))
  conj : ∀ g : W, ∃ g' : W', ∀ v, D (ρ g v) = ρ' g' (D v)
  cmp : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → Compat χ a b → Compat χ' (lam a) (lam b)

/-- the vertex map of a shift between two systems -/
noncomputable def shW (lam : (B →₀ ℝ) → (B' →₀ ℝ)) (w : (B →₀ ℝ) → ℤ) (D : (B →₀ ℝ) →ₗ[ℝ] (B' →₀ ℝ)) (v : CPFVtx B) : CPFVtx B' :=
  ⟨lam v.root, ((-1 : ℝ) ^ (w v.root)) • D v.pt⟩

section facts
variable {e : ℤ} {lam : (B →₀ ℝ) → (B' →₀ ℝ)} {w : (B →₀ ℝ) → ℤ} {D : (B →₀ ℝ) →ₗ[ℝ] (B' →₀ ℝ)} {s0 : W'} (hS : Shift2 cs χ cs' χ' e lam w D s0)

include hS in
theorem Shift2.pt {a : B →₀ ℝ} (ha : a ∈ aPos cs) {g : W} {g' : W'} (hg : ∀ v, D (ρ g v) = ρ' g' (D v)) :
    D (ρ g (xv χ a)) = ρ' (g' * s0⁻¹) (lft χ' (w a) (xv χ' (lam a))) := by
  rw [hg, rmul, hS.vec a ha, rinv]

include hM hM' hS d in
theorem Shift2.facet {p : Finset (CPFVtx B)} (hp : p ∈ facets (cpf cs χ)) : p.image (shW lam w D) ∈ facets (cpf cs' χ') := by
  classical
  obtain ⟨a, g, ha, hA⟩ := (facet_iff cs χ hM 0 _).1 hp
  rw [vset_zero cs χ hM ha] at hA
  obtain ⟨g', hg'⟩ := hS.conj g
  have hmem : ∀ i, a i ∈ aPos cs := fun i => FANCHAR.mem_ap cs χ ha i
  have hinj : Function.Injective fun i => lam (a (d.symm i)) := fun i j h => d.symm.injective (ha.1 (hS.inj _ (hmem _) _ (hmem _) h))
  have hL : Lists χ' (fun i => lam (a (d.symm i))) := by
    refine ⟨hinj, ?_⟩
    have h1 : Finset.univ.image (fun i => lam (a (d.symm i))) ∈ gammaC χ' := by
      have h2 := (F44.Bridge.mem_gammaC_iff χ _).1 ha.2.1
      refine (F44.Bridge.mem_gammaC_iff χ' _).2 ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hS.mem _ (hmem _)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        have hij : a (d.symm i) ≠ a (d.symm j) := fun h => hxy (by rw [h])
        exact hS.cmp _ (hmem _) _ (hmem _) hij (h2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hij)
    refine ⟨h1, fun E hE hsub => Finset.eq_of_subset_of_card_le hsub ?_⟩
    obtain ⟨-, g1, hg1, hEg, hgc⟩ := F60.gamma_pure cs' χ' E hE
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact (Finset.card_le_card hEg).trans hgc.le
  have hkey : ∀ i, shW lam w D ⟨a i, ρ g (xv χ (a i))⟩ = cls (lam (a i)) (w (a i)) (ρ' (g' * s0⁻¹) (lft χ' (w (a i)) (xv χ' (lam (a i))))) := fun i => by
    unfold shW cls; dsimp only; rw [hS.pt cs χ cs' χ' (hmem i) hg']
  have htime : ∀ i, time χ' (lam (a i)) (w (a i)) = levIdx χ (a i) + e := fun i => by
    have := hS.lev _ (hmem i); unfold time; rw [hS.ord]; exact this
  have hlr := lev_range cs χ hM ha
  refine (facet_iff cs' χ' hM' e _).2 ⟨_, g' * s0⁻¹, hL, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have hx' : x ∈ (p : Set (CPFVtx B)) := hx
    rw [hA] at hx'
    obtain ⟨i, rfl⟩ := hx'
    refine ⟨d i, w (a i), ?_, ?_, ?_⟩
    · beta_reduce; rw [d.symm_apply_apply, htime]; linarith [(hlr i).1]
    · beta_reduce; rw [d.symm_apply_apply, htime, hS.ord]; linarith [(hlr i).2]
    · beta_reduce; rw [d.symm_apply_apply]; exact hkey i
  · rintro ⟨i', m, h1, h2, rfl⟩
    obtain ⟨i, rfl⟩ := d.surjective i'
    beta_reduce at h1 h2 ⊢
    rw [d.symm_apply_apply] at h1 h2 ⊢
    have : m = w (a i) := time_inj cs' χ' h1 h2 (by rw [htime]; linarith [(hlr i).1]) (by rw [htime, hS.ord]; linarith [(hlr i).2])
    rw [this, ← hkey]
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ ?_)
    have : (⟨a i, ρ g (xv χ (a i))⟩ : CPFVtx B) ∈ (p : Set (CPFVtx B)) := by rw [hA]; exact ⟨i, rfl⟩
    exact this

include hM hM' hS in
/-- a shift on the rays -/
theorem Shift2.ray {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {k' : (B' →₀ ℝ) → ZMod (2 * (χ'.order + 2))} (hk' : IsDecoration cs' χ' k')
    (b : Bool) {v : CPFVtx B} (hv : v.root ∈ aPos cs) :
    xiRay χ' k' ⟨b, shW lam w D v⟩ = ROTCM.rotL B' (Real.pi * (e : ℝ) / ((χ.order : ℝ) + 2)) (LinearMap.prodMap D D (xiRay χ k ⟨b, v⟩)) := by
  obtain ⟨a, y⟩ := v
  have hP : ∀ (n : ℤ) (y : B →₀ ℝ), LinearMap.prodMap D D (ROTCM.phv χ.order n y) = ROTCM.phv χ.order n (D y) := fun n y => by
    simp [ROTCM.phv, LinearMap.prodMap_apply]
  have hval : ∀ a ∈ aPos cs, ∀ (y : B →₀ ℝ) (b : Bool), xiRay χ k ⟨b, ⟨a, y⟩⟩ = ROTCM.phv χ.order ((levIdx χ a : ℤ) + if b then 1 else 0) y := by
    intro a ha y b
    rw [ROTCM.ray_phv]
    refine ROTCM.phv_congr ?_ y
    push_cast
    rw [ZMod.natCast_zmod_val, HXT41.eq_kDec_of_isDecoration cs hM χ hk a ha]; rfl
  have hval' : ∀ a ∈ aPos cs', ∀ (y : B' →₀ ℝ) (b : Bool), xiRay χ' k' ⟨b, ⟨a, y⟩⟩ = ROTCM.phv χ'.order ((levIdx χ' a : ℤ) + if b then 1 else 0) y := by
    intro a ha y b
    rw [ROTCM.ray_phv]
    refine ROTCM.phv_congr ?_ y
    push_cast
    rw [ZMod.natCast_zmod_val, HXT41.eq_kDec_of_isDecoration cs' hM' χ' hk' a ha]; rfl
  unfold shW
  dsimp only at hv ⊢
  rw [hval' _ (hS.mem a hv), hval a hv, hP, rot_phv', ← phv_sgn χ.order _ (-(w a)) (D y), show ((-1 : ℝ) ^ (-(w a))) = (-1 : ℝ) ^ (w a) by rw [zpow_neg, ← inv_zpow, inv_neg_one], hS.ord]
  congr 1
  have := hS.lev a hv
  linarith
end facts

/-- the linear map with `α_i ↦ α_{d i}` between two systems -/
noncomputable def dh (d : B ≃ B') : (B →₀ ℝ) →ₗ[ℝ] (B' →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ d

theorem dh_apply (v : B →₀ ℝ) : dh d v = Finsupp.mapDomain d v := rfl
theorem dh_simple (i : B) : dh d (simpleRoot i) = simpleRoot (d i) := F59.OppAux.mapDomain_simpleRoot d i
theorem dh_neg (i : B) : dh d (-simpleRoot i) = -simpleRoot (d i) := by rw [map_neg, dh_simple]
theorem dh_inj : Function.Injective (dh d) := Finsupp.mapDomain_injective d.injective
theorem dh_eq_neg {a : B →₀ ℝ} {i : B} (h : dh d a = -simpleRoot (d i)) : a = -simpleRoot i := dh_inj d (h.trans (dh_neg d i).symm)

include hdM in
theorem dh_mem {a : B →₀ ℝ} (ha : a ∈ aPos cs) : dh d a ∈ aPos cs' := F49.BaseApi.mapDomain_mem_aPos cs' cs d (fun k l => (hdM k l).symm) a ha

include hdM in
theorem dh_conj (g : W) : ∃ g' : W', ∀ v, dh d (ρ g v) = ρ' g' (dh d v) := by
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs' cs d (fun k l => (hdM k l).symm)
  refine ⟨φ g, ?_⟩
  induction g using cs.simple_induction_left with
  | one => intro v; rw [map_one, map_one, map_one]; rfl
  | mul_simple_left g i ih =>
    intro v
    rw [map_mul φ, rmul, rmul, ← ih, hφ, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, dh_simple]
    congr 3
    exact (F49.BaseApi.form_mapDomain d (fun k l => (hdM k l).symm) i (ρ g v)).symm

theorem van2 (b : Bool) : F59.OppAux.EmbVan χ' d b := fun l hl => absurd (d.apply_symm_apply l) (hl _)

section keep
variable (hc : ∀ i, χ'.colour (d i) = χ.colour i)

include hdM hc in
theorem em0 : F59.OppAux.IsEmb χ' χ d := ⟨d.injective, fun k l => (hdM k l).symm, fun k => (hc k).symm⟩

include hdM hc in
theorem lv0 (p : ℕ) {a : B →₀ ℝ} (ha : a ∈ lev χ p) : dh d a ∈ lev χ' p := by
  have hR := (em0 cs χ cs' χ' d hdM hc).riter_eq (van2 cs' χ' d) (p / 2)
  unfold lev at ha ⊢
  split_ifs at ha ⊢ with h
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    exact ⟨-simpleRoot (d j), ⟨d j, (hc j).trans hj, rfl⟩, by rw [dh_apply, ← hR, ← dh_apply, dh_neg]⟩
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    exact ⟨simpleRoot (d j), ⟨d j, (hc j).trans hj, rfl⟩, by rw [dh_apply, ← hR, ← dh_apply, dh_simple]⟩

include hM hM' hdM hc in
theorem sh0 (hord : χ'.order = χ.order) : Shift2 cs χ cs' χ' 0 (dh d) (fun _ => 0) (dh d) 1 where
  ord := hord
  mem a ha := dh_mem cs cs' d hdM ha
  inj a _ b _ h := dh_inj d h
  lev a ha := by
    obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ ha
    rw [F79.Base.levEq cs' hM' χ' (by rw [hord]; exact h1) (lv0 cs χ cs' χ' d hdM hc _ h2)]; ring
  vec a ha := by
    rw [lft_zero, map_one]
    exact (em0 cs χ cs' χ' d hdM hc).xv_eq (van2 cs' χ' d) a
  conj := dh_conj cs cs' d hdM
  cmp a _ b _ _ h := (em0 cs χ cs' χ' d hdM hc).compat_lift (van2 cs' χ' d) h
end keep

section swap
variable (hc : ∀ i, χ'.colour (d i) = !χ.colour i)

include hdM hc in
theorem em1 : F59.OppAux.IsEmb χ' (sw cs χ) d := ⟨d.injective, fun k l => (hdM k l).symm, fun k => (hc k).symm⟩

include hdM hc in
theorem dh_prod (b : Bool) (v : B →₀ ℝ) : ρ' (χ'.prod b) (dh d v) = dh d (ρ (χ.prod (!b)) v) := by
  rw [← sw_prod]
  exact (em1 cs χ cs' χ' d hdM hc).prod_apply b (van2 cs' χ' d b) v

include hdM hc in
theorem tau_dh (e : Bool) (a : B →₀ ℝ) : F49.tauC χ' e (dh d a) = dh d (F49.tauC χ (!e) a) := by
  rw [← swap_tau cs χ]
  exact (em1 cs χ cs' χ' d hdM hc).tauC e (van2 cs' χ' d e) a

/-- the map of the labels in the case of two exchanged colours -/
noncomputable def la1 (d : B ≃ B') (a : B →₀ ℝ) : B' →₀ ℝ := F49.tauC χ' true (dh d a)

include hdM in
theorem la1_mem {a : B →₀ ℝ} (ha : a ∈ aPos cs) : la1 cs' χ' d a ∈ aPos cs' := F59.OppAux.tauC_mem cs' χ' true (dh_mem cs cs' d hdM ha)

include hdM hc in
theorem la1_R (a : B →₀ ℝ) : la1 cs' χ' d (Rphi χ a) = Rphi χ' (la1 cs' χ' d a) := by
  unfold la1
  rw [F59.OppAux.Rphi_eq_tauC, F59.OppAux.Rphi_eq_tauC, tau_dh cs χ cs' χ' d hdM hc, tau_dh cs χ cs' χ' d hdM hc, tau_dh cs χ cs' χ' d hdM hc, tau_dh cs χ cs' χ' d hdM hc]
  simp only [Bool.not_true, Bool.not_false]

include hdM hc in
theorem la1_iter (a : B →₀ ℝ) (n : ℕ) : la1 cs' χ' d ((Rphi χ)^[n] a) = (Rphi χ')^[n] (la1 cs' χ' d a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', la1_R cs χ cs' χ' d hdM hc, ih]

include hc in
theorem la1_white {i : B} (hi : χ.colour i = false) : la1 cs' χ' d (-simpleRoot i) = simpleRoot (d i) := by
  unfold la1
  rw [dh_neg]
  unfold F49.tauC
  rw [if_neg, map_neg]
  · rw [F59.OppAux.prod_simpleRoot_same χ' (by rw [hc, hi]; rfl), neg_neg]
  · rintro ⟨j, hj, h⟩
    have := F59.OppAux.simpleRoot_inj (neg_injective h)
    rw [← this, hc, hi] at hj; exact hj rfl

include hc in
theorem la1_black {j : B} (hj : χ.colour j = true) : la1 cs' χ' d (simpleRoot j) = Rphi χ' (-simpleRoot (d j)) := by
  have hdj : χ'.colour (d j) = false := by rw [hc, hj]; rfl
  unfold la1
  rw [dh_simple, F59.OppAux.Rphi_eq_tauC]
  have h1 : F49.tauC χ' false (-simpleRoot (d j)) = simpleRoot (d j) := by
    unfold F49.tauC
    rw [if_neg, map_neg, F59.OppAux.prod_simpleRoot_same χ' hdj, neg_neg]
    rintro ⟨l, hl, h⟩
    rw [← F59.OppAux.simpleRoot_inj (neg_injective h)] at hl; exact hl hdj
  rw [h1]

include hM' hdM hc in
theorem lv1 (hord : χ'.order = χ.order) {p : ℕ} (hp : p ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ p) : la1 cs' χ' d a ∈ lev χ' ((p + 1) % (χ.order + 2)) := by
  have h0 : ∀ i, χ'.colour i = false → -simpleRoot i ∈ lev χ' 0 := fun i hi => ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have h1 : ∀ i, χ'.colour i = true → simpleRoot i ∈ lev χ' 1 := fun i hi => ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  unfold lev at ha
  split_ifs at ha with h
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    rw [la1_iter cs χ cs' χ' d hdM hc, la1_white cs χ cs' χ' d hc hj]
    have := lev_iter cs' χ' hM' (by omega) (h1 (d j) (by rw [hc, hj]; rfl)) (p / 2)
    rwa [show 1 + 2 * (p / 2) = p + 1 by omega, hord] at this
  · obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ha
    rw [la1_iter cs χ cs' χ' d hdM hc, la1_black cs χ cs' χ' d hc hj, ← Function.iterate_succ_apply]
    have := lev_iter cs' χ' hM' (by omega) (h0 (d j) (by rw [hc, hj]; rfl)) (p / 2 + 1)
    rwa [show 0 + 2 * (p / 2 + 1) = p + 1 by omega, hord] at this

include hdM hc in
theorem cm1 (v : B →₀ ℝ) : ρ' (χ'.prod true) (dh d (gam χ v)) = gam χ' (ρ' (χ'.prod true) (dh d v)) := by
  unfold gam
  rw [rmul, rmul, dh_prod cs χ cs' χ' d hdM hc, dh_prod cs χ cs' χ' d hdM hc, dh_prod cs χ cs' χ' d hdM hc, dh_prod cs χ cs' χ' d hdM hc]
  simp only [Bool.not_true, Bool.not_false]

include hM hM' hdM hc in
theorem sh1 (hord : χ'.order = χ.order) : Shift2 cs χ cs' χ' 1 (la1 cs' χ' d) (w1 cs χ) (dh d) (χ'.prod true) where
  ord := hord
  mem a ha := la1_mem cs cs' χ' d hdM ha
  inj a ha b hb h := by
    unfold la1 at h
    have := congrArg (F49.tauC χ' true) h
    rw [tau2 cs' χ' true (dh_mem cs cs' d hdM ha), tau2 cs' χ' true (dh_mem cs cs' d hdM hb)] at this
    exact dh_inj d this
  lev a ha := by
    obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ ha
    have h3 := F79.Base.levEq cs' hM' χ' (by have := Nat.mod_lt (levIdx χ a + 1) (show 0 < χ.order + 2 by omega); omega) (lv1 cs χ cs' χ' hM' d hdM hc hord h1 h2)
    have htop := (F44.top_levels cs χ (F44.OptApi.levelsL1_at cs hM χ)).2
    rw [h3]
    unfold w1
    by_cases h : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [if_pos h]
      have : levIdx χ a = χ.order + 1 := F79.Base.levEq cs hM χ le_rfl (by rw [htop]; exact h)
      rw [this, show χ.order + 1 + 1 = χ.order + 2 by ring, Nat.mod_self]; push_cast; ring
    · rw [if_neg h]
      have : levIdx χ a ≠ χ.order + 1 := fun h' => h (by rw [h', htop] at h2; exact h2)
      rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
  vec a ha := by
    have hsub := F44.Bridge.xv_sub cs χ a
    unfold w1
    by_cases h : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [if_pos h]
      obtain ⟨i, hi, rfl⟩ := h
      have hdi : χ'.colour (d i) = false := by rw [hc, hi]; rfl
      have h1 : la1 cs' χ' d (-simpleRoot i) = -simpleRoot (d i) := by
        unfold la1 F49.tauC
        rw [dh_neg, if_pos ⟨d i, by rw [hdi]; decide, rfl⟩]
      have h2 : xv χ' (la1 cs' χ' d (-simpleRoot i)) = -ρ' (χ'.prod false) (dh d (xv χ (-simpleRoot i))) := by
        rw [h1, F44.Bridge.xv_eq_iff]
        rw [map_neg, rmul, ← rmul cs' (χ'.prod false), F44.Bridge.prod_mul_self, map_one]
        change _ - -(ρ' (χ'.prod true) (dh d _)) = _
        have e1 : dh d (-simpleRoot i) = dh d (xv χ (-simpleRoot i)) - ρ' (χ'.prod false) (ρ' (χ'.prod true) (dh d (xv χ (-simpleRoot i)))) := by
          conv_lhs => rw [← hsub]
          rw [map_sub, rmul, dh_prod cs χ cs' χ' d hdM hc true, dh_prod cs χ cs' χ' d hdM hc false]
          simp only [Bool.not_true, Bool.not_false]
        have e2 := congrArg (ρ' (χ'.prod false)) e1
        rw [map_sub, ← rmul cs' (χ'.prod false) (χ'.prod false), F44.Bridge.prod_mul_self, map_one, dh_neg, map_neg, F59.OppAux.prod_simpleRoot_same χ' hdi, neg_neg] at e2
        change _ = _ - ρ' (χ'.prod true) (dh d _) at e2
        rw [sub_neg_eq_add, e2]; abel
      have h3 := FANFLIP.lft_succ cs' χ' 0 (xv χ' (la1 cs' χ' d (-simpleRoot i)))
      rw [zero_add, FANFLIP.lft_zero] at h3
      rw [h3, h2, map_neg, neg_neg, rmul, ← rmul cs' (χ'.prod false), F44.Bridge.prod_mul_self, map_one]
      rfl
    · rw [if_neg h, lft_zero]
      have h1 : la1 cs' χ' d a = ρ' (χ'.prod true) (dh d a) := by
        unfold la1 F49.tauC
        rw [if_neg]
        rintro ⟨l, hl, h'⟩
        refine h ⟨d.symm l, ?_, dh_eq_neg d (by rw [h', d.apply_symm_apply])⟩
        have := hc (d.symm l)
        rw [d.apply_symm_apply] at this
        cases h2 : χ.colour (d.symm l)
        · rw [h2] at this; exact absurd this hl
        · rfl
      rw [h1, F44.Bridge.xv_eq_iff]
      have e1 := cm1 cs χ cs' χ' d hdM hc (xv χ a)
      unfold gam at e1
      rw [← e1, ← map_sub, ← map_sub, hsub]
  conj := dh_conj cs cs' d hdM
  cmp a ha b hb hab h := by
    unfold la1
    rw [← (F49.BaseApi.tau_eq16 cs' χ').1, ← (F49.BaseApi.tau_eq16 cs' χ').1]
    refine (F44.Bridge.compat_sphi cs' hM' χ' (dh_mem cs cs' d hdM ha) (dh_mem cs cs' d hdM hb) (fun h' => hab (dh_inj d h'))).2 ?_
    exact (em1 cs χ cs' χ' d hdM hc).compat_lift (van2 cs' χ' d) ((F49.OptColind.compat_swap cs χ (sw cs χ) (fun _ => rfl) a ha b hb).2 h)

end swap

end
end SGX

/-! ### Part SXW -/

namespace SGX
open F1 F16 F74 F18 ROTCM L85Cyc HXL85CYC PERMCM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ
set_option linter.unusedSectionVars false

theorem tL_inj {B : Type} (c : Bool) (g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) (φ : ℝ) {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (h : tL c g φ z = tL c g φ z') : z = z' := by
  have h0 : tL c g φ (z - z') = 0 := by rw [map_sub, h, sub_self]
  rw [tL_app] at h0
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  dsimp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hcs := Real.sin_sq_add_cos_sq φ
  have e1 : g (z - z').1 = 0 := by
    have : (Real.sin φ ^ 2 + Real.cos φ ^ 2) • g (z - z').1 = Real.cos φ • (Real.cos φ • g (z - z').1 - (cond c (-1) 1 * Real.sin φ) • g (z - z').2) +
        Real.sin φ • (Real.sin φ • g (z - z').1 + (cond c (-1) 1 * Real.cos φ) • g (z - z').2) := by module
    rwa [hcs, one_smul, h1, h2, smul_zero, smul_zero, add_zero] at this
  have e2 : (cond c (-1) 1 : ℝ) • g (z - z').2 = 0 := by
    have : (Real.sin φ ^ 2 + Real.cos φ ^ 2) • ((cond c (-1) 1 : ℝ) • g (z - z').2) = Real.cos φ • (Real.sin φ • g (z - z').1 + (cond c (-1) 1 * Real.cos φ) • g (z - z').2) -
        Real.sin φ • (Real.cos φ • g (z - z').1 - (cond c (-1) 1 * Real.sin φ) • g (z - z').2) := by module
    rwa [hcs, one_smul, h1, h2, smul_zero, smul_zero, sub_zero] at this
  have e3 : g (z - z').2 = 0 := (smul_eq_zero.1 e2).resolve_left (by cases c <;> norm_num)
  refine sub_eq_zero.1 (Prod.ext ?_ ?_)
  · exact g.injective (e1.trans (map_zero g).symm)
  · exact g.injective (e3.trans (map_zero g).symm)

/-- each map of an irreducible group has an action, and the action maps faces to faces -/
theorem act_exists (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 = e.toNat) (c b : Bool) :
    ∃ T : CPFVtx Q.B → CPFVtx Q.B, IsAct Q k c g j b T ∧ ∀ s ∈ cpf Q.cs Q.chi, s.image T ∈ cpf Q.cs Q.chi := by
  have hX := halves Q hω hk
  obtain ⟨τ, hτr, hτf, hτh⟩ : ∃ τ : XiVtx Q.B → XiVtx Q.B, (∀ c' ∈ Xi Q.cs Q.chi ω k, ∀ a ∈ c', xiRay Q.chi k (τ a) = tL c g (ang Q j) (xiRay Q.chi k a)) ∧
      (∀ c' ∈ Xi Q.cs Q.chi ω k, c'.image τ ∈ Xi Q.cs Q.chi ω k) ∧ ∀ v, (τ v).half = v.half := by
    cases c
    · exact exists_lin Q hω hk he hj
    · obtain ⟨τ, hτ⟩ := exists_anti Q hω hk he hj; exact ⟨τ, hτ.ray, hτ.face, hτ.half⟩
  have hmk : ∀ v, (⟨b, (τ ⟨b, v⟩).vtx⟩ : XiVtx Q.B) = τ ⟨b, v⟩ := fun v => by
    have := hτh ⟨b, v⟩
    calc (⟨b, (τ ⟨b, v⟩).vtx⟩ : XiVtx Q.B) = ⟨(τ ⟨b, v⟩).half, (τ ⟨b, v⟩).vtx⟩ := by rw [this]
      _ = _ := rfl
  refine ⟨fun v => (τ ⟨b, v⟩).vtx, fun v hv => ?_, fun s hs => ?_⟩
  · have h1 := sing_Xi Q hω hk (b := b) hv
    refine ⟨F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k (hτf _ h1) (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)), ?_⟩
    rw [hmk]; exact hτr _ h1 _ (Finset.mem_singleton_self _)
  · refine (hX b _).1 ?_
    have h2 := hτf _ ((hX b s).2 hs)
    rw [Finset.image_image] at h2 ⊢
    rwa [show (XiVtx.mk b ∘ fun v => (τ ⟨b, v⟩).vtx) = τ ∘ XiVtx.mk b from funext hmk]

/-- the map between two irreducible systems: `z ↦ ζ^j u' D z` or `z ↦ ζ^j u' D conj(z)` with `D α_i = α_{d i}` -/
theorem two_exists (Q Q' : CoxFactor) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    {k' : (Q'.B →₀ ℝ) → ZMod (2 * (Q'.chi.order + 2))} (hk' : IsDecoration Q'.cs Q'.chi k') (d : Q.B ≃ Q'.B) (hdM : ∀ x y, Q'.M (d x) (d y) = Q.M x y) {e : Bool}
    (hc : ∀ x, Q'.chi.colour (d x) = xor (Q.chi.colour x) e) (u : Q'.G) {j : ℕ} (hj : j % 2 = e.toNat) (c b : Bool) :
    ∃ T : CPFVtx Q.B → CPFVtx Q'.B, (∀ s ∈ cpf Q.cs Q.chi, s.image T ∈ cpf Q'.cs Q'.chi) ∧ ∀ v ∈ verts (cpf Q.cs Q.chi),
      xiRay Q'.chi k' ⟨b, T v⟩ =
        (Real.cos (an Q.chi.order j) • F16.CoxeterSystem.geometricRepresentation Q'.cs u (dh d (xiRay Q.chi k ⟨b, v⟩).1) -
            (cond c (-1) 1 * Real.sin (an Q.chi.order j)) • F16.CoxeterSystem.geometricRepresentation Q'.cs u (dh d (xiRay Q.chi k ⟨b, v⟩).2),
          Real.sin (an Q.chi.order j) • F16.CoxeterSystem.geometricRepresentation Q'.cs u (dh d (xiRay Q.chi k ⟨b, v⟩).1) +
            (cond c (-1) 1 * Real.cos (an Q.chi.order j)) • F16.CoxeterSystem.geometricRepresentation Q'.cs u (dh d (xiRay Q.chi k ⟨b, v⟩).2)) := by
  have hord : Q'.chi.order = Q.chi.order := order_iso Q.cs Q.chi Q'.cs Q'.chi d hdM hc
  obtain ⟨ω', hω'⟩ := F9.Glue.exists_isFundamentalWeights Q'.cs
  obtain ⟨lam, w, s0, hS⟩ : ∃ lam w s0, Shift2 Q.cs Q.chi Q'.cs Q'.chi (e.toNat : ℤ) lam w (dh d) s0 := by
    cases e
    · exact ⟨_, _, _, sh0 Q.cs Q.chi Q.irr Q'.cs Q'.chi Q'.irr d hdM (fun i => by rw [hc]; simp) hord⟩
    · exact ⟨_, _, _, sh1 Q.cs Q.chi Q.irr Q'.cs Q'.chi Q'.irr d hdM (fun i => by rw [hc]; simp) hord⟩
  -- the shift maps faces to faces
  have hσ : ∀ s ∈ cpf Q.cs Q.chi, s.image (shW lam w (dh d)) ∈ cpf Q'.cs Q'.chi := fun s hs => by
    obtain ⟨f, hf, hsf⟩ : ∃ f ∈ facets (cpf Q.cs Q.chi), s ⊆ f := by
      obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image ((cpf Q.cs Q.chi).filter fun f => s ⊆ f) Finset.card ⟨s, Finset.mem_filter.2 ⟨hs, Finset.Subset.refl _⟩⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
      exact ⟨f, mem_fc.2 ⟨h1, fun t ht h => Finset.eq_of_subset_of_card_le h (hmax t (Finset.mem_filter.2 ⟨ht, h2.trans h⟩))⟩, h2⟩
    exact (F16.cpf_isComplex Q'.cs Q'.chi).2 _ (mem_fc.1 (hS.facet Q.cs Q.chi Q.irr Q'.cs Q'.chi Q'.irr d hf)).1 _ (Finset.image_subset_image hsf)
  -- the second factor
  let g' : (Q'.B →₀ ℝ) ≃ₗ[ℝ] (Q'.B →₀ ℝ) := LinearEquiv.ofInjectiveEndo (F16.CoxeterSystem.geometricRepresentation Q'.cs u) (rho_inj Q'.cs u)
  have hg' : ∀ y, g' y = F16.CoxeterSystem.geometricRepresentation Q'.cs u y := fun _ => rfl
  have hT' : Typ Q' g' false := ⟨u, 1, fun _ _ => rfl, fun i => by simp, fun i => rfl⟩
  obtain ⟨j', hj', hφ⟩ : ∃ j' : ℕ, j' % 2 = false.toNat ∧ ∃ m : ℕ, an Q.chi.order j' = cond c (an Q.chi.order j + Real.pi * (e.toNat : ℝ) / ((Q.chi.order : ℝ) + 2))
      (an Q.chi.order j - Real.pi * (e.toNat : ℝ) / ((Q.chi.order : ℝ) + 2) + (m : ℝ) * (2 * Real.pi)) := by
    have hh : (Q.chi.order : ℝ) + 2 ≠ 0 := by positivity
    cases c
    · refine ⟨j + (2 * Q.chi.order + 3) * e.toNat, ?_, e.toNat, ?_⟩
      · cases e
        · simpa using hj
        · simp only [Bool.toNat_true, Bool.toNat_false, mul_one] at hj ⊢; omega
      · unfold an; push_cast; rw [cond_false]; field_simp; ring
    · refine ⟨j + e.toNat, ?_, 0, ?_⟩
      · cases e
        · simpa using hj
        · simp only [Bool.toNat_true, Bool.toNat_false] at hj ⊢; omega
      · unfold an; push_cast; rw [cond_true]; ring
  obtain ⟨m, hφ⟩ := hφ
  obtain ⟨A, hA1, hA2⟩ := act_exists Q' hω' hk' hT' hj' c b
  refine ⟨fun v => A (shW lam w (dh d) v), fun s hs => ?_, fun v hv => ?_⟩
  · have := hA2 _ (hσ s hs); rwa [Finset.image_image] at this
  · have hvr : v.root ∈ aPos Q.cs := ((F44.Vert.mem_verts_cpf Q.cs Q.chi _).1 hv).1
    have hv' : shW lam w (dh d) v ∈ verts (cpf Q'.cs Q'.chi) := by
      have h1 := hσ {v} (Finset.mem_filter.1 hv).2
      rw [Finset.image_singleton] at h1
      exact vert_of' _ _ h1 (Finset.mem_singleton_self _)
    have h1 := (hA1 _ hv').2
    rw [hS.ray Q.cs Q.chi Q.irr Q'.cs Q'.chi Q'.irr hk hk' b hvr] at h1
    refine h1.trans ?_
    have hang : ang Q' j' = an Q.chi.order j' := by unfold ang an; rw [hord]
    rw [tL_app, hang, rotL_apply]
    simp only [hg', LinearMap.prodMap_apply, map_sub, map_add, map_smul]
    have hZ : (((e.toNat : ℤ)) : ℝ) = (e.toNat : ℝ) := by push_cast; rfl
    rw [hZ]
    set θ := Real.pi * (e.toNat : ℝ) / ((Q.chi.order : ℝ) + 2) with hθ
    cases c
    · rw [cond_false] at hφ
      have hφ2 : an Q.chi.order j = (an Q.chi.order j' + θ) - (m : ℝ) * (2 * Real.pi) := by rw [hφ]; ring
      rw [hφ2, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi, Real.cos_add, Real.sin_add]
      simp only [cond_false]
      refine Prod.ext ?_ ?_
      · dsimp only; module
      · dsimp only; module
    · rw [cond_true] at hφ
      have hφ2 : an Q.chi.order j = an Q.chi.order j' - θ := by rw [hφ]; ring
      rw [hφ2, Real.cos_sub, Real.sin_sub]
      simp only [cond_true]
      refine Prod.ext ?_ ?_
      · dsimp only; module
      · dsimp only; module

section Red
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} (D : Blocks cs χ)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the isomorphism of the diagrams of the components `i` and `π i` -/
theorem comp_equiv {π : Equiv.Perm (Σ a, D.J a)} {e : (Σ a, D.J a) → Bool} {δ : Equiv.Perm B} (hδ : ∀ s t, M (δ s) (δ t) = M s t)
    (hx : ∀ (i : Σ a, D.J a) (x : (D.Q i.1).B), (∃ x', δ (D.e i.1 i.2 x) = D.e (π i).1 (π i).2 x') ∧ χ.colour (δ (D.e i.1 i.2 x)) = xor (χ.colour (D.e i.1 i.2 x)) (e i))
    (i : Σ a, D.J a) : ∃ d : (D.Q i.1).B ≃ (D.Q (π i).1).B, (∀ x, δ (D.e i.1 i.2 x) = D.e (π i).1 (π i).2 (d x)) ∧ (∀ x y, (D.Q (π i).1).M (d x) (d y) = (D.Q i.1).M x y) ∧
      ∀ x, (D.Q (π i).1).chi.colour (d x) = xor ((D.Q i.1).chi.colour x) (e i) := by
  choose d hd using fun x => (hx i x).1
  have hinj : Function.Injective d := fun x y h => by
    have h1 := hd x
    rw [h, ← hd y] at h1
    have := D.inj i.1 i.2 x i.1 i.2 y (δ.injective h1)
    simpa using this
  have hsurj : Function.Surjective d := fun x' => by
    obtain ⟨l, x, hl⟩ := cov' D (δ.symm (D.e (π i).1 (π i).2 x'))
    obtain ⟨y, hy⟩ := (hx l x).1
    rw [hl, δ.apply_symm_apply] at hy
    have h2 : i = l := π.injective (cmp_uniq D hy)
    subst h2
    refine ⟨x, ?_⟩
    have h1 := hd x
    rw [hl, δ.apply_symm_apply] at h1
    have := D.inj _ _ _ _ _ _ h1
    simpa using this.symm
  refine ⟨Equiv.ofBijective d ⟨hinj, hsurj⟩, hd, fun x y => ?_, fun x => ?_⟩
  · change (D.Q (π i).1).M (d x) (d y) = _
    rw [D.mat (π i).1 (π i).2, ← hd, ← hd, hδ, ← D.mat]
  · change (D.Q (π i).1).chi.colour (d x) = _
    rw [D.col (π i).1 (π i).2, ← hd, (hx i x).2, ← D.col]

variable {k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))} (hk : ∀ a, IsDecoration (D.Q a).cs (D.Q a).chi (k a))

include hk in
/-- two vertices of one component with the same ray are equal -/
theorem rayD_inj (b : Bool) (i : Σ a, D.J a) {v v' : CPFVtx (D.Q i.1).B} (hv : v ∈ verts (cp D i)) (hv' : v' ∈ verts (cp D i)) (h : rayD D k b i v = rayD D k b i v') : v = v' := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights (D.Q i.1).cs
  have h1 : xiRay (D.Q i.1).chi (k i.1) ⟨b, v⟩ = xiRay (D.Q i.1).chi (k i.1) ⟨b, v'⟩ :=
    Prod.ext (Ei_inj D i (congrArg Prod.fst h)) (Ei_inj D i (congrArg Prod.snd h))
  exact congrArg XiVtx.vtx (ray_eq (D.Q i.1).cs (D.Q i.1).chi (fan (D.Q i.1) hω (hk i.1)) (sing_Xi (D.Q i.1) hω (hk i.1) (b := b) hv) (sing_Xi (D.Q i.1) hω (hk i.1) (b := b) hv') h1)

include hk in
/-- the action exists -/
theorem gam_exists {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {π : Equiv.Perm (Σ a, D.J a)} {e : (Σ a, D.J a) → Bool} (hG : GTyp D g π e) (c : (Σ a, D.J a) → Bool)
    {j : (Σ a, D.J a) → ℕ} (hj : ∀ i, j i % 2 = (e i).toNat) (b : Bool) : ∃ T, IsGam D k g π c j b T ∧ ∀ s ∈ cpf cs χ, s.image T ∈ cpf cs χ := by
  classical
  obtain ⟨u, δ, hδ, hg, hx⟩ := hG
  have hstep : ∀ i : Σ a, D.J a, ∃ Ti : CPFVtx (D.Q i.1).B → CPFVtx (D.Q (π i).1).B, (∀ s ∈ cp D i, s.image Ti ∈ cp D (π i)) ∧
      ∀ v ∈ verts (cp D i), rayD D k b (π i) (Ti v) = tL (c i) g (an (D.Q i.1).chi.order (j i)) (rayD D k b i v) := by
    intro i
    obtain ⟨d, h1, h2, h3⟩ := comp_equiv D hδ hx i
    obtain ⟨u', hu'⟩ := restr D (π i) u
    obtain ⟨Ti, h4, h5⟩ := two_exists (D.Q i.1) (D.Q (π i).1) (hk i.1) (hk (π i).1) d h2 h3 u' (hj i) (c i) b
    refine ⟨Ti, h4, fun v hv => ?_⟩
    have hres : ∀ y, Ei D (π i) (F16.CoxeterSystem.geometricRepresentation (D.Q (π i).1).cs u' (dh d y)) = g (Ei D i y) := by
      intro y
      rw [← hu']
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' h h' => rw [map_add, map_add, map_add, h, h', map_add, map_add]
      | single l t =>
        have : (Finsupp.single l t : (D.Q i.1).B →₀ ℝ) = t • simpleRoot l := by simp [simpleRoot]
        rw [this, map_smul, map_smul, map_smul, map_smul, map_smul, dh_simple, Ei_simple, Ei_simple, hg, h1]
    unfold rayD
    rw [h5 v hv, tL_app]
    refine Prod.ext ?_ ?_
    · change Ei D (π i) (_ • _ - _ • _) = _ • g (Ei D i _) - _ • g (Ei D i _)
      rw [map_sub, map_smul, map_smul, hres, hres]; rfl
    · change Ei D (π i) (_ • _ + _ • _) = _ • g (Ei D i _) + _ • g (Ei D i _)
      rw [map_add, map_smul, map_smul, hres, hres]; rfl
  choose Ti hT1 hT2 using hstep
  have hTv : ∀ i, ∀ x ∈ verts (cp D i), Ti i x ∈ verts (cp D (π i)) := fun i x hx => by
    have h1 := hT1 i {x} (Finset.mem_filter.1 hx).2
    rw [Finset.image_singleton] at h1
    exact vert_of' _ _ h1 (Finset.mem_singleton_self _)
  have hglue : ∀ v : CPFVtx B, ∃ y : CPFVtx B, ∀ i, ∀ x ∈ verts (cp D i), em D i x = v → y = em D (π i) (Ti i x) := by
    intro v
    by_cases hv : v ∈ verts (cpf cs χ)
    · obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v hv
      refine ⟨em D (π i) (Ti i x), fun i' x' hx' h => ?_⟩
      have h1 := (data D).2.2.1 i' x' hx' i x hx h
      simp only [Sigma.mk.injEq] at h1
      obtain ⟨rfl, h2⟩ := h1
      rw [eq_of_heq h2]
    · exact ⟨v, fun i x hx h => absurd (h ▸ (data D).1 i x hx) hv⟩
  choose T hT using hglue
  have hTe : ∀ i, ∀ x ∈ verts (cp D i), T (em D i x) = em D (π i) (Ti i x) := fun i x hx => hT _ i x hx rfl
  refine ⟨T, fun i v hv => ⟨Ti i v, hTv i v hv, hTe i v hv, hT2 i v hv⟩, fun s hs => ?_⟩
  have hsv : s ⊆ verts (cpf cs χ) := fun v hv => vert_of' _ _ hs hv
  have hs2 : s.image T ⊆ verts (cpf cs χ) := fun y hy => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v (hsv hv)
    rw [hTe i x hx]; exact (data D).1 _ _ (hTv i x hx)
  refine (face_iff D hs2).2 fun i' => ?_
  obtain ⟨i, rfl⟩ := π.surjective i'
  have : pt D (s.image T) (π i) = (pt D s i).image (Ti i) := by
    ext y
    rw [mem_pt]
    constructor
    · rintro ⟨hy, h1⟩
      obtain ⟨v, hv, h2⟩ := Finset.mem_image.1 h1
      obtain ⟨i2, x, hx, rfl⟩ := (data D).2.1 v (hsv hv)
      rw [hTe i2 x hx] at h2
      have h3 := (data D).2.2.1 _ _ (hTv i2 x hx) _ _ hy h2
      have h4 : i2 = i := π.injective (congrArg Sigma.fst h3)
      subst h4
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
      exact Finset.mem_image.2 ⟨x, (mem_pt D).2 ⟨hx, hv⟩, h3⟩
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := (mem_pt D).1 hx
      exact ⟨hTv i x h1, Finset.mem_image.2 ⟨_, h2, hTe i x h1⟩⟩
  rw [this]
  exact hT1 i _ ((face_iff D hsv).1 hs i)

include hk in
/-- two actions agree on the vertices -/
theorem gam_uniq {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {π : Equiv.Perm (Σ a, D.J a)} {c : (Σ a, D.J a) → Bool} {j : (Σ a, D.J a) → ℕ} {b : Bool} {T T' : CPFVtx B → CPFVtx B}
    (hT : IsGam D k g π c j b T) (hT' : IsGam D k g π c j b T') : ∀ v ∈ verts (cpf cs χ), T v = T' v := by
  intro v hv
  obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v hv
  obtain ⟨y, hy, h1, h2⟩ := hT i x hx
  obtain ⟨y', hy', h1', h2'⟩ := hT' i x hx
  have h3 : y = y' := rayD_inj D hk b (π i) hy hy' (h2.trans h2'.symm)
  exact h1.trans (h3 ▸ h1'.symm)

include hk in
/-- each action is an automorphism of `CPF(W)` -/
theorem gam_aut {g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)} {π : Equiv.Perm (Σ a, D.J a)} {e c : (Σ a, D.J a) → Bool} (hG : GTyp D g π e) {j : (Σ a, D.J a) → ℕ}
    (hj : ∀ i, j i % 2 = (e i).toNat) {b : Bool} {T : CPFVtx B → CPFVtx B} (hT : IsGam D k g π c j b T) :
    Set.BijOn T ↑(verts (cpf cs χ)) ↑(verts (cpf cs χ)) ∧ ∀ s ⊆ verts (cpf cs χ), (s ∈ cpf cs χ ↔ s.image T ∈ cpf cs χ) := by
  classical
  obtain ⟨T', hT', hf'⟩ := gam_exists D hk hG c hj b
  have hsv : ∀ s ∈ cpf cs χ, s ⊆ verts (cpf cs χ) := fun s hs v hv => vert_of' _ _ hs hv
  have hf : ∀ s ∈ cpf cs χ, s.image T ∈ cpf cs χ := fun s hs => by
    rw [Finset.image_congr (g := T') fun v hv => gam_uniq D hk hT hT' v (hsv s hs hv)]; exact hf' s hs
  have hmaps : ∀ v ∈ verts (cpf cs χ), T v ∈ verts (cpf cs χ) := fun v hv => by
    have h1 := hf {v} (Finset.mem_filter.1 hv).2
    rw [Finset.image_singleton] at h1
    exact vert_of' _ _ h1 (Finset.mem_singleton_self _)
  have hinj : ∀ v ∈ verts (cpf cs χ), ∀ v' ∈ verts (cpf cs χ), T v = T v' → v = v' := by
    intro v hv v' hv' h
    obtain ⟨i, x, hx, rfl⟩ := (data D).2.1 v hv
    obtain ⟨i', x', hx', rfl⟩ := (data D).2.1 v' hv'
    obtain ⟨y, hy, h1, h2⟩ := hT i x hx
    obtain ⟨y', hy', h1', h2'⟩ := hT i' x' hx'
    have h3 := (data D).2.2.1 _ _ hy _ _ hy' (h1.symm.trans (h.trans h1'))
    have h4 : i = i' := π.injective (congrArg Sigma.fst h3)
    subst h4
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h3
    subst h3
    rw [rayD_inj D hk b i hx hx' (tL_inj _ _ _ (h2.symm.trans h2'))]
  have himg : ∀ s ⊆ verts (cpf cs χ), ∀ t ⊆ verts (cpf cs χ), s.image T = t.image T → s = t := by
    have key : ∀ s ⊆ verts (cpf cs χ), ∀ t ⊆ verts (cpf cs χ), s.image T = t.image T → s ⊆ t := fun s hs t ht h v hv => by
      have h1 := Finset.mem_image_of_mem T hv
      rw [h] at h1
      obtain ⟨v', hv', h2⟩ := Finset.mem_image.1 h1
      rwa [← hinj v' (ht hv') v (hs hv) h2]
    exact fun s hs t ht h => (key s hs t ht h).antisymm (key t ht s hs h.symm)
  have hvv : (verts (cpf cs χ)).image T = verts (cpf cs χ) :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps) (Finset.card_image_of_injOn (fun v hv v' hv' h => hinj v hv v' hv' h)).ge
  have hcc : (cpf cs χ).image (Finset.image T) = cpf cs χ :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hf) (Finset.card_image_of_injOn (fun s hs t ht h => himg s (hsv s hs) t (hsv t ht) h)).ge
  refine ⟨⟨fun v hv => hmaps v hv, fun v hv v' hv' h => hinj v hv v' hv' h, fun y hy => ?_⟩, fun s hs => ⟨hf s, fun h => ?_⟩⟩
  · have h1 : y ∈ (verts (cpf cs χ)).image T := by rw [hvv]; exact hy
    obtain ⟨v, hv, h2⟩ := Finset.mem_image.1 h1
    exact ⟨v, hv, h2⟩
  · rw [← hcc] at h
    obtain ⟨t, ht, h2⟩ := Finset.mem_image.1 h
    rwa [← himg t (hsv t ht) s hs h2]

end Red

/-- `g` an isometry of `V` that normalises `W`. Then `g = u δ` permutes the components by `π` and has a type `e i` on each
component. For each choice of `c i` and of exponents `j i` with the parity of `e i`, and each copy `b`, the map that is `z ↦ ζ_i^(j i) g z` (`c i = false`) or
`z ↦ ζ_i^(j i) g conj(z)` (`c i = true`) on `V_i ⊗ ℂ`, `ζ_i = exp(iπ/(h_i + 2))`, has an action `T` on the vertices of the copy `b` of `CPF(W)`. Each such action is an automorphism of `CPF(W)`,
and its orbit complex is pure and Cohen-Macaulay over `ℤ`. -/
def SIGNEXT_RED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (k : ∀ a, ((D.Q a).B →₀ ℝ) → ZMod (2 * ((D.Q a).chi.order + 2))), (∀ a, IsDecoration (D.Q a).cs (D.Q a).chi (k a)) →
    ∀ g : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ), (∀ x y, F16.CoxeterMatrix.geometricForm M (g x) (g y) = F16.CoxeterMatrix.geometricForm M x y) →
    (∀ w : W, ∃ w' : W, ∀ y, g (F16.CoxeterSystem.geometricRepresentation cs w y) = F16.CoxeterSystem.geometricRepresentation cs w' (g y)) →
    (∃ π e, GTyp D g π e) ∧ ∀ (π : Equiv.Perm (Σ a, D.J a)) (e : (Σ a, D.J a) → Bool), GTyp D g π e →
      ∀ (c : (Σ a, D.J a) → Bool) (j : (Σ a, D.J a) → ℕ), (∀ i, j i % 2 = (e i).toNat) → ∀ b : Bool,
        (∃ T, IsGam D k g π c j b T) ∧ ∀ T, IsGam D k g π c j b T →
          (Set.BijOn T ↑(verts (cpf cs χ)) ↑(verts (cpf cs χ)) ∧ ∀ s ⊆ verts (cpf cs χ), (s ∈ cpf cs χ ↔ s.image T ∈ cpf cs χ)) ∧
          IsPure (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T)

theorem unitProof_SIGNEXT_RED : SIGNEXT_RED := by
  intro B W _ _ _ _ M cs χ D k hk g hiso hnor
  refine ⟨gtyp_exists D hiso hnor, fun π e hG c j hj b => ⟨?_, fun T hT => ?_⟩⟩
  · obtain ⟨T, hT, -⟩ := gam_exists D hk hG c hj b; exact ⟨T, hT⟩
  · have h := gam_aut D hk hG hj hT
    exact ⟨h, cm_B2 D hk hnor hG hj h.1 h.2 hT⟩

end SGX

/-! ### Part SXY -/

namespace SGX
open F1 F16 F74 F18 ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
set_option linter.unusedSectionVars false

/-- for an exponent of the wrong parity the map `z ↦ ζ^j g conj(z)` has no action on the copies of `CPF(W)` -/
theorem parity_sharp (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    {g : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ)} {e : Bool} (he : Typ Q g e) {j : ℕ} (hj : j % 2 ≠ e.toNat) : ¬ ∃ T, IsActionOf Q ω k g j T := by
  rintro ⟨T, hT⟩
  obtain ⟨T', hT'⟩ := action_exists Q hω hk he (j := j + 1) (by cases e <;> simp only [Bool.toNat_true, Bool.toNat_false] at hj ⊢ <;> omega)
  obtain ⟨i⟩ := Q.irr.1
  have hv : (⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) :=
    (F44.Vert.mem_verts_cpf Q.cs Q.chi _).2 ⟨F59.OppAux.neg_simple_mem_aPos Q.cs i, 1, by rw [map_one]; rfl⟩
  obtain ⟨h1, h2⟩ := hT false _ hv
  obtain ⟨h3, h4⟩ := hT' false _ hv
  have hang : ang Q (j + 1) = Real.pi * ((1 : ℤ) : ℝ) / ((Q.chi.order : ℝ) + 2) + ang Q j := by unfold ang; push_cast; ring
  have h5 : ∀ z, cL g (ang Q (j + 1)) z = ROTCM.rotL Q.B (Real.pi * ((1 : ℤ) : ℝ) / ((Q.chi.order : ℝ) + 2)) (cL g (ang Q j) z) := by
    intro z
    rw [hang, cL_apply, cL_apply, rotL_apply, Real.cos_add, Real.sin_add]
    refine Prod.ext ?_ ?_
    · dsimp only; module
    · dsimp only; module
  rw [h5, ← h2] at h4
  have h6 : ∀ w : CPFVtx Q.B, ROTCM.rotL Q.B (Real.pi * ((1 : ℤ) : ℝ) / ((Q.chi.order : ℝ) + 2)) (xiRay Q.chi k ⟨false, w⟩) = xiRay Q.chi k ⟨true, w⟩ := by
    rintro ⟨a, y⟩
    rw [ROTCM.ray_phv, ROTCM.ray_phv, rot_phv']
    congr 1
  rw [h6] at h4
  have h7 := ray_eq Q.cs Q.chi (fan Q hω hk) (sing_Xi Q hω hk h3) (sing_Xi Q hω hk h1) h4
  exact Bool.false_ne_true (congrArg XiVtx.half h7)

def UNIT_SIGNEXTMAPS : Prop := SIGNEXT_IRR ∧ SIGNEXT_RED

theorem unitProof_SIGNEXTMAPS : UNIT_SIGNEXTMAPS := ⟨unitProof_SIGNEXT_IRR, unitProof_SIGNEXT_RED⟩

end SGX
