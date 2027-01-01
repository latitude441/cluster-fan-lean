/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base012.Glue
public import Library.Base012.Struct
public import Library.Base012.Link
public import Library.Base012.Dim
public import Library.Base012.Var
public import Library.Base012.Kun
public import Library.Base005.Main
public import Library.Base010.Main
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Top

open F1 F12

attribute [local instance high] Finset.decidableDforallFinset

/-! ## Internal: generic algebra (tensor products, quotients) -/

section Alg

/-- a surjection from a subsingleton has a subsingleton target. -/
theorem subsingleton_of_surj {M N : Type*} (f : M → N) (hf : Function.Surjective f)
    (h : Subsingleton M) : Subsingleton N :=
  ⟨fun a b => by
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    rw [Subsingleton.elim x y]⟩

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- a tensor product with a subsingleton left factor is a subsingleton. -/
theorem tensor_subsingleton_left (h : Subsingleton M) : Subsingleton (TensorProduct R M N) := by
  have key : ∀ x : TensorProduct R M N, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- a tensor product with a subsingleton right factor is a subsingleton. -/
theorem tensor_subsingleton_right (h : Subsingleton N) : Subsingleton (TensorProduct R M N) := by
  have key : ∀ x : TensorProduct R M N, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- (step (v), left factor): `⨆_j range (f_j ⊗ id) = range (I.subtype ⊗ id)` with
`I = ⨆_j range f_j`. -/
theorem iSup_range_map_left {ι : Type*} {P : ι → Type*} [∀ j, AddCommMonoid (P j)]
    [∀ j, Module R (P j)] (f : ∀ j, P j →ₗ[R] M) :
    (⨆ j, LinearMap.range (TensorProduct.map (f j) (LinearMap.id : N →ₗ[R] N))) =
      LinearMap.range
        (TensorProduct.map (⨆ j, LinearMap.range (f j)).subtype (LinearMap.id : N →ₗ[R] N)) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    have hj : ∀ x, f j x ∈ ⨆ j, LinearMap.range (f j) := fun x =>
      Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ x)
    rintro x ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul p n =>
      exact ⟨(⟨f j p, hj p⟩ : ↥(⨆ j, LinearMap.range (f j))) ⊗ₜ n, by
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rintro x ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul i n =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
      refine Submodule.iSup_induction (fun j => LinearMap.range (f j))
        (motive := fun m => m ⊗ₜ[R] n ∈ ⨆ j, LinearMap.range
          (TensorProduct.map (f j) (LinearMap.id : N →ₗ[R] N))) i.2 ?_ ?_ ?_
      · rintro j _ ⟨p, rfl⟩
        exact Submodule.mem_iSup_of_mem j ⟨p ⊗ₜ n, by rw [TensorProduct.map_tmul, LinearMap.id_apply]⟩
      · rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
      · intro a b ha hb; rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- (step (v), right factor): `⨆_j range (id ⊗ g_j) = range (id ⊗ J.subtype)` with
`J = ⨆_j range g_j`. -/
theorem iSup_range_map_right {ι : Type*} {P : ι → Type*} [∀ j, AddCommMonoid (P j)]
    [∀ j, Module R (P j)] (g : ∀ j, P j →ₗ[R] N) :
    (⨆ j, LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (g j))) =
      LinearMap.range
        (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (⨆ j, LinearMap.range (g j)).subtype) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    have hj : ∀ x, g j x ∈ ⨆ j, LinearMap.range (g j) := fun x =>
      Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ x)
    rintro x ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul m p =>
      exact ⟨m ⊗ₜ (⟨g j p, hj p⟩ : ↥(⨆ j, LinearMap.range (g j))), by
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rintro x ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul m i =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
      refine Submodule.iSup_induction (fun j => LinearMap.range (g j))
        (motive := fun n => m ⊗ₜ[R] n ∈ ⨆ j, LinearMap.range
          (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (g j))) i.2 ?_ ?_ ?_
      · rintro j _ ⟨p, rfl⟩
        exact Submodule.mem_iSup_of_mem j ⟨m ⊗ₜ p, by rw [TensorProduct.map_tmul, LinearMap.id_apply]⟩
      · rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      · intro a b ha hb; rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- (step (iv)): if `e ∘ g = h ∘ k` with `k` onto, then `e (range g) = range h`. -/
theorem map_range_of_comm {P Q S T : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q]
    [Module R Q] [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T]
    (e : P ≃ₗ[R] Q) (g : S →ₗ[R] P) (h : T →ₗ[R] Q) (k : S → T) (hk : Function.Surjective k)
    (hc : ∀ x, e (g x) = h (k x)) :
    Submodule.map e.toLinearMap (LinearMap.range g) = LinearMap.range h := by
  ext q
  constructor
  · rintro ⟨p, ⟨r, rfl⟩, rfl⟩
    exact ⟨k r, (hc r).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hk t
    exact ⟨g s, ⟨s, rfl⟩, hc s⟩

/-- (steps (iv)-(vi), pure algebra): `e : X ≅ H ⊗ N` carrying each `range g_y` onto
`range (f_y ⊗ id)` and each `range g'_z` onto `range (id ⊗ f'_z)` induces
`X / (⨆ range g_y ⊔ ⨆ range g'_z) ≅ (H / ⨆ range f_y) ⊗ (N / ⨆ range f'_z)`. -/
theorem quot_tensor_iso {X H N : Type*} [AddCommGroup X] [Module R X] [AddCommGroup H] [Module R H]
    [AddCommGroup N] [Module R N] (e : X ≃ₗ[R] TensorProduct R H N)
    {ιA ιB : Type*} {PA QA : ιA → Type*} [∀ y, AddCommMonoid (PA y)] [∀ y, Module R (PA y)]
    [∀ y, AddCommMonoid (QA y)] [∀ y, Module R (QA y)]
    {PB QB : ιB → Type*} [∀ z, AddCommMonoid (PB z)] [∀ z, Module R (PB z)]
    [∀ z, AddCommMonoid (QB z)] [∀ z, Module R (QB z)]
    (gA : ∀ y, QA y →ₗ[R] X) (fA : ∀ y, PA y →ₗ[R] H) (gB : ∀ z, QB z →ₗ[R] X)
    (fB : ∀ z, PB z →ₗ[R] N)
    (hA : ∀ y, ∃ k : QA y → TensorProduct R (PA y) N, Function.Surjective k ∧
      ∀ x, e (gA y x) = TensorProduct.map (fA y) LinearMap.id (k x))
    (hB : ∀ z, ∃ k : QB z → TensorProduct R H (PB z), Function.Surjective k ∧
      ∀ x, e (gB z x) = TensorProduct.map LinearMap.id (fB z) (k x)) :
    Nonempty ((X ⧸ ((⨆ y, LinearMap.range (gA y)) ⊔ (⨆ z, LinearMap.range (gB z)))) ≃ₗ[R]
      TensorProduct R (H ⧸ (⨆ y, LinearMap.range (fA y))) (N ⧸ (⨆ z, LinearMap.range (fB z)))) := by
  have hmap : Submodule.map e.toLinearMap
      ((⨆ y, LinearMap.range (gA y)) ⊔ (⨆ z, LinearMap.range (gB z))) =
      LinearMap.range (TensorProduct.map (⨆ y, LinearMap.range (fA y)).subtype LinearMap.id) ⊔
        LinearMap.range (TensorProduct.map LinearMap.id (⨆ z, LinearMap.range (fB z)).subtype) := by
    rw [Submodule.map_sup, Submodule.map_iSup, Submodule.map_iSup, ← iSup_range_map_left,
      ← iSup_range_map_right]
    congr 1
    · refine iSup_congr fun y => ?_
      obtain ⟨k, hk, hc⟩ := hA y
      exact map_range_of_comm e _ _ k hk hc
    · refine iSup_congr fun z => ?_
      obtain ⟨k, hk, hc⟩ := hB z
      exact map_range_of_comm e _ _ k hk hc
  exact ⟨(Submodule.Quotient.equiv _ _ e hmap).trans
    (TensorProduct.quotientTensorQuotientEquiv _ _).symm⟩

end Alg

/-! ## Internal: facts of the setting -/

section Aux

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/-- an induced subcomplex without a vertex has dimension `-1`. -/
theorem dim_induced_of_not_hasVertex {V : Type} [LinearOrder V] (A : Finset (Finset V))
    (M : Finset V) (hA : IsComplex A) (h : ¬ HasVertex (induced A M)) : dim (induced A M) = -1 := by
  have h0 : ∀ s ∈ induced A M, s.card = 0 := by
    intro s hs
    rw [Finset.card_eq_zero]
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
    simp only [induced, Finset.mem_filter] at hs
    refine h ⟨v, ?_⟩
    simp only [induced, Finset.mem_filter]
    exact ⟨hA.2 s hs.1 {v} (Finset.singleton_subset_iff.2 hv), Finset.singleton_subset_iff.2 (hs.2 hv)⟩
  have hs : (induced A M).sup Finset.card = 0 :=
    le_antisymm (Finset.sup_le fun s hs => (h0 s hs).le) (Nat.zero_le _)
  simp only [dim, hs, Nat.cast_zero, zero_sub]

omit [Fintype VA] [Fintype VB] in
/-- every bad vertex `c ∈ M = joinFace MA MB` is a vertex of `X`. -/
theorem bad_vertex (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B) :
    ∀ c ∈ joinFace MA MB, ({c} : Finset (VA ⊕ₗ VB)) ∈ blockComplex A B MA MB := by
  intro c hc
  rcases (Struct.mem_joinFace_iff MA MB c).1 hc with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
  · rw [← Struct.joinFace_singleton_left (VB := VB) y]
    exact (Struct.joinFace_mem_blockComplex A B MA MB _ _).2
      ⟨hMAv y hy, hB.1, Or.inr (Finset.empty_inter _)⟩
  · rw [← Struct.joinFace_singleton_right (VA := VA) z]
    exact (Struct.joinFace_mem_blockComplex A B MA MB _ _).2
      ⟨hA.1, hMBv z hz, Or.inl (Finset.empty_inter _)⟩

omit [Fintype VA] [Fintype VB] in
/-- in a pure `X`, the links of the bad vertices vanish below `dim X - 1`. -/
theorem link_bad_vanish (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB)) :
    ∀ c ∈ joinFace MA MB, ∀ k : ℤ, k < dim (blockComplex A B MA MB) - 1 →
      Subsingleton (homology (link (blockComplex A B MA MB) {c}) k) := by
  intro c hc k hk
  have hv := bad_vertex A B MA MB hA hB hMAv hMBv c hc
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  have hcm := hL {c} hv (Finset.singleton_nonempty c)
  have hdim := Link.dim_link_of_isPure _ hX hpure c hv
  exact (F5.lowerVanishing_of_isCM _ hcm).2 k (by rw [hdim]; exact hk)

/-- Auxiliary statement. -/
theorem base_vanish (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    ∀ i : ℤ, i < dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1 →
      Subsingleton (homology (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) i) := by
  intro i hi
  have ha := Dim.blockLV_a A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL
  have hAD := F5.lowerVanishing_of_isCM _ ha.2.2.2.1
  have hBD := F5.lowerVanishing_of_isCM _ ha.2.1
  rw [Struct.induced_blockComplex_good]
  exact F5.join_vanish _ _ _ _ hAD.1 hBD.1 hAD.2 hBD.2 i hi

theorem incl_surjective (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB)) :
    ∀ i : ℤ, i ≤ dim (blockComplex A B MA MB) - 1 →
      Function.Surjective
        (inclHom (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) (blockComplex A B MA MB) i) := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  have hC := Struct.blockComplex_bad_independent A B MA MB hIA hIB
  have hlk := link_bad_vanish A B MA MB hA hB hMAv hMBv hL hpure
  have h := F10.ex0_inclHom (blockComplex A B MA MB) (joinFace MA MB) hX hC
    (fun c hc k hk => hlk c hc k (by omega))
  intro i hi
  by_cases h2 : i ≤ dim (blockComplex A B MA MB) - 2
  · exact (h.1 i h2).2
  · obtain rfl : i = dim (blockComplex A B MA MB) - 1 := by omega
    exact h.2

/-- `H~_i(X) = 0` for `i ≤ dim X - 1` and `i < p' + q' + 1`. -/
theorem low_vanish (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB)) :
    ∀ i : ℤ, i ≤ dim (blockComplex A B MA MB) - 1 →
      i < dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1 →
      Subsingleton (homology (blockComplex A B MA MB) i) := by
  intro i hi hi'
  exact subsingleton_of_surj _ (incl_surjective A B MA MB hA hB hMAv hMBv hIA hIB hL hpure i hi)
    (base_vanish A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL i hi')

/-- (steps (ii)-(iii)): -/
theorem range_capSum_split (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (n : ℤ) :
    LinearMap.range (capSum (blockComplex A B MA MB) (joinFace MA MB) n) =
      (⨆ y : MA, LinearMap.range (inclHom (join (link A {(y : VA)}) (induced B MBᶜ))
          (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) n)) ⊔
        (⨆ z : MB, LinearMap.range (inclHom (join (induced A MAᶜ) (link B {(z : VB)}))
          (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) n)) := by
  have hlkA : ∀ y ∈ MA, link (blockComplex A B MA MB) {toLex (Sum.inl y)} =
      join (link A {y}) (induced B MBᶜ) := fun y hy => by
    rw [← Struct.joinFace_singleton_left (VB := VB) y,
      Link.link_blockComplex_badA A B MA MB hA hB y hy]
  have hlkB : ∀ z ∈ MB, link (blockComplex A B MA MB) {toLex (Sum.inr z)} =
      join (induced A MAᶜ) (link B {z}) := fun z hz => by
    rw [← Struct.joinFace_singleton_right (VA := VA) z,
      Link.link_blockComplex_badB A B MA MB hA hB z hz]
  rw [Var.range_capSum]
  apply le_antisymm
  · refine iSup_le fun c => ?_
    rcases (Struct.mem_joinFace_iff MA MB c.1).1 c.2 with ⟨y, hy, hcy⟩ | ⟨z, hz, hcz⟩
    · have h : link (blockComplex A B MA MB) {(c : VA ⊕ₗ VB)} =
          join (link A {y}) (induced B MBᶜ) := by rw [hcy, hlkA y hy]
      rw [h]
      exact le_sup_of_le_left (le_iSup_of_le (⟨y, hy⟩ : MA) le_rfl)
    · have h : link (blockComplex A B MA MB) {(c : VA ⊕ₗ VB)} =
          join (induced A MAᶜ) (link B {z}) := by rw [hcz, hlkB z hz]
      rw [h]
      exact le_sup_of_le_right (le_iSup_of_le (⟨z, hz⟩ : MB) le_rfl)
  · refine sup_le (iSup_le fun y => ?_) (iSup_le fun z => ?_)
    · have hc : toLex (Sum.inl (y : VA)) ∈ joinFace MA MB :=
        (Struct.mem_joinFace_iff MA MB _).2 (Or.inl ⟨y, y.2, rfl⟩)
      refine le_iSup_of_le (⟨_, hc⟩ : joinFace MA MB) ?_
      show _ ≤ LinearMap.range (inclHom (link (blockComplex A B MA MB) {toLex (Sum.inl (y : VA))})
        (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) n)
      rw [hlkA y y.2]
    · have hc : toLex (Sum.inr (z : VB)) ∈ joinFace MA MB :=
        (Struct.mem_joinFace_iff MA MB _).2 (Or.inr ⟨z, z.2, rfl⟩)
      refine le_iSup_of_le (⟨_, hc⟩ : joinFace MA MB) ?_
      show _ ≤ LinearMap.range (inclHom (link (blockComplex A B MA MB) {toLex (Sum.inr (z : VB))})
        (induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ) n)
      rw [hlkB z z.2]

/-- generalise, then
`subst`: `H~_n(Y) / (y-images ⊔ z-images) ≅ H~_{p'}(A) ⊗ H~_{q'}(B)`, `n = p' + q' + 1`. -/
theorem core_iso (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2)
    (Y : Finset (Finset (VA ⊕ₗ VB))) (hY : Y = join (induced A MAᶜ) (induced B MBᶜ))
    {Z : Type} [AddCommGroup Z] [Module ℤ Z]
    (R0 : Submodule ℤ (homology Y (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1)))
    (hR0 : R0 =
        (⨆ y : MA, LinearMap.range (inclHom (join (link A {(y : VA)}) (induced B MBᶜ)) Y
            (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1))) ⊔
          (⨆ z : MB, LinearMap.range (inclHom (join (induced A MAᶜ) (link B {(z : VB)})) Y
            (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1))))
    (c0 : Z ≃ₗ[ℤ] (homology Y (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) ⧸ R0)) :
    Nonempty (Z ≃ₗ[ℤ]
      TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  subst hY
  subst hR0
  have ha := Dim.blockLV_a A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL
  have hc := Dim.blockLV_c_dimEq A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure
  have hADc : IsComplex (induced A MAᶜ) := ha.2.2.2.1.1
  have hBDc : IsComplex (induced B MBᶜ) := ha.2.1.1
  have hdy : ∀ y ∈ MA, dim (link A {y}) = dim (induced A MAᶜ) := fun y hy => by
    rw [hc.1 y hy]; omega
  have hdz : ∀ z ∈ MB, dim (link B {z}) = dim (induced B MBᶜ) := fun z hz => by
    rw [hc.2 z hz]; omega
  obtain ⟨e, he⟩ := Kun.join_top_homology (induced A MAᶜ) (induced B MBᶜ)
    (dim (induced A MAᶜ)) (dim (induced B MBᶜ)) hADc hBDc rfl rfl

  obtain ⟨q⟩ := quot_tensor_iso (R := ℤ) e.toAddEquiv.toIntLinearEquiv
    (fun y : MA => inclHom (join (link A {(y : VA)}) (induced B MBᶜ))
      (join (induced A MAᶜ) (induced B MBᶜ)) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1))
    (fun y : MA => inclHom (link A {(y : VA)}) (induced A MAᶜ) (dim (induced A MAᶜ)))
    (fun z : MB => inclHom (join (induced A MAᶜ) (link B {(z : VB)}))
      (join (induced A MAᶜ) (induced B MBᶜ)) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1))
    (fun z : MB => inclHom (link B {(z : VB)}) (induced B MBᶜ) (dim (induced B MBᶜ)))
    (fun y => by
      obtain ⟨e', he'⟩ := he (link A {(y : VA)}) (induced B MBᶜ) (ha.1 y y.2).1 hBDc
        (Link.link_badA_subset A MA hA hIA y y.2) (Finset.Subset.refl _) (hdy y y.2) rfl
      rw [Var.inclHom_self _ hBDc] at he'
      have hk : ∃ k : homology (join (link A {(y : VA)}) (induced B MBᶜ)) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) →
          TensorProduct ℤ (homology (link A {(y : VA)}) (dim (induced A MAᶜ)))
            (homology (induced B MBᶜ) (dim (induced B MBᶜ))),
          Function.Surjective k ∧ ∀ x, e (inclHom (join (link A {(y : VA)}) (induced B MBᶜ))
            (join (induced A MAᶜ) (induced B MBᶜ)) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) x) =
            TensorProduct.map (inclHom (link A {(y : VA)}) (induced A MAᶜ) (dim (induced A MAᶜ)))
              LinearMap.id (k x) := ⟨e', e'.surjective, he'⟩
      obtain ⟨k, hk1, hk2⟩ := hk
      refine ⟨k, hk1, fun x => ?_⟩
      simp only [AddEquiv.coe_toIntLinearEquiv, LinearEquiv.coe_toAddEquiv]
      exact hk2 x)
    (fun z => by
      obtain ⟨e', he'⟩ := he (induced A MAᶜ) (link B {(z : VB)}) hADc (ha.2.2.1 z z.2).1
        (Finset.Subset.refl _) (Link.link_badB_subset B MB hB hIB z z.2) rfl (hdz z z.2)
      rw [Var.inclHom_self _ hADc] at he'
      have hk : ∃ k : homology (join (induced A MAᶜ) (link B {(z : VB)})) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) →
          TensorProduct ℤ (homology (induced A MAᶜ) (dim (induced A MAᶜ)))
            (homology (link B {(z : VB)}) (dim (induced B MBᶜ))),
          Function.Surjective k ∧ ∀ x, e (inclHom (join (induced A MAᶜ) (link B {(z : VB)}))
            (join (induced A MAᶜ) (induced B MBᶜ)) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) x) =
            TensorProduct.map LinearMap.id
              (inclHom (link B {(z : VB)}) (induced B MBᶜ) (dim (induced B MBᶜ))) (k x) :=
        ⟨e', e'.surjective, he'⟩
      obtain ⟨k, hk1, hk2⟩ := hk
      refine ⟨k, hk1, fun x => ?_⟩
      simp only [AddEquiv.coe_toIntLinearEquiv, LinearEquiv.coe_toAddEquiv]
      exact hk2 x)

  obtain ⟨cA⟩ := Var.cap_quotient A MA hA hIA (dim (induced A MAᶜ)) (fun y hy =>
    (F5.lowerVanishing_of_isCM _ (ha.1 y hy)).2 _ (by rw [hdy y hy]; omega))
  obtain ⟨cB⟩ := Var.cap_quotient B MB hB hIB (dim (induced B MBᶜ)) (fun z hz =>
    (F5.lowerVanishing_of_isCM _ (ha.2.2.1 z hz)).2 _ (by rw [hdz z hz]; omega))
  have hrA := Var.range_capSum A MA (dim (induced A MAᶜ))
  have hrB := Var.range_capSum B MB (dim (induced B MBᶜ))
  have eA := (cA.trans (Submodule.quotEquivOfEq _ _ hrA)).symm
  have eB := (cB.trans (Submodule.quotEquivOfEq _ _ hrB)).symm
  exact ⟨(c0.toAddEquiv.trans (q.trans (TensorProduct.congr eA eB)).toAddEquiv).toIntLinearEquiv⟩

/-- `H~_{p'+q'+1}(X) ≅ H~_{p'}(A) ⊗ H~_{q'}(B)` in the high regime. -/
theorem high_iso (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2) :
    Nonempty (homology (blockComplex A B MA MB) (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) ≃ₗ[ℤ]
      TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  have hX := Struct.blockComplex_isComplex A B MA MB hA hB
  have hC := Struct.blockComplex_bad_independent A B MA MB hIA hIB
  have hlk := link_bad_vanish A B MA MB hA hB hMAv hMBv hL hpure
  obtain ⟨c0⟩ := Var.cap_quotient (blockComplex A B MA MB) (joinFace MA MB) hX hC
    (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) (fun c hc => hlk c hc _ (by omega))
  have hY : induced (blockComplex A B MA MB) (joinFace MA MB)ᶜ =
      join (induced A MAᶜ) (induced B MBᶜ) := Struct.induced_blockComplex_good A B MA MB
  have hS := range_capSum_split A B MA MB hA hB (dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1)
  exact core_iso A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd _ hY _ hS c0

end Aux

section BLV

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/-- if `X` is pure and
`dim X = p' + q' + 1`, then `X` has lower vanishing. -/
theorem blockLV_d_low (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1) :
    LowerVanishing (blockComplex A B MA MB) := by
  intro i hi
  exact low_vanish A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure i (by omega) (by omega)

/-- if `X` is pure and
`d = dim X = p' + q' + 2`, then `H~_k(X; ℤ) = 0` for every `k < d - 1` and
`H~_{d-1}(X; ℤ) ≅ H~_{p'}(A; ℤ) ⊗_ℤ H~_{q'}(B; ℤ)`. -/
theorem blockLV_d_high (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2) :
    (∀ k : ℤ, k < dim (blockComplex A B MA MB) - 1 →
        Subsingleton (homology (blockComplex A B MA MB) k)) ∧
      Nonempty (homology (blockComplex A B MA MB) (dim (blockComplex A B MA MB) - 1) ≃ₗ[ℤ]
        TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  refine ⟨fun k hk => low_vanish A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure k (by omega)
    (by omega), ?_⟩
  have hn : dim (blockComplex A B MA MB) - 1 = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1 := by
    omega
  rw [hn]
  exact high_iso A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd

/-- Auxiliary statement. -/
theorem lv_of_high (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2)
    (hT : Subsingleton
      (TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ))))) :
    LowerVanishing (blockComplex A B MA MB) := by
  obtain ⟨h1, ⟨eX⟩⟩ := blockLV_d_high A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd
  intro i hi
  by_cases h : i < dim (blockComplex A B MA MB) - 1
  · exact h1 i h
  · obtain rfl : i = dim (blockComplex A B MA MB) - 1 := by omega
    exact eX.toEquiv.subsingleton

theorem tensor_subsingleton_of_not_covered (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2)
    (hcov : ¬ Covered A B MA MB) :
    Subsingleton
      (TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  have ha := Dim.blockLV_a A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL
  have hc := Dim.blockLV_c_dimEq A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure
  by_cases hAD : HasVertex (induced A MAᶜ)
  · by_cases hBD : HasVertex (induced B MBᶜ)
    · by_cases hfA : ∀ a ∈ facets A, (a ∩ MA).Nonempty
      · by_cases hfB : ∀ b ∈ facets B, (b ∩ MB).Nonempty
        · exact absurd ⟨hd, hAD, hBD, hfA, hfB⟩ hcov
        · -- a facet of `B` inside `MBᶜ`: `A` is CM of dimension `p' + 1`
          obtain ⟨b, hbf, hbM⟩ : ∃ b ∈ facets B, ¬ (b ∩ MB).Nonempty := by
            by_contra hcon
            exact hfB fun b hb => by_contra fun h => hcon ⟨b, hb, h⟩
          have hbs : b ⊆ MBᶜ := fun v hv => Finset.mem_compl.2 fun hvM =>
            hbM ⟨v, Finset.mem_inter.2 ⟨hv, hvM⟩⟩
          have hAcm := ha.2.2.2.2.1 ⟨b, hbf, hbs⟩
          obtain ⟨y, hy⟩ := hMA
          have h1 := Dim.dim_le_of_isIndependent A MA hA hIA
          have h2 := Link.dim_link_add_one_le A hA y (hMAv y hy)
          have h3 := hc.1 y hy
          exact tensor_subsingleton_left
            ((F5.lowerVanishing_of_isCM A hAcm).2 _ (by omega))
      · -- a facet of `A` inside `MAᶜ`: `B` is CM of dimension `q' + 1`
        obtain ⟨a, haf, haM⟩ : ∃ a ∈ facets A, ¬ (a ∩ MA).Nonempty := by
          by_contra hcon
          exact hfA fun a ha => by_contra fun h => hcon ⟨a, ha, h⟩
        have has : a ⊆ MAᶜ := fun v hv => Finset.mem_compl.2 fun hvM =>
          haM ⟨v, Finset.mem_inter.2 ⟨hv, hvM⟩⟩
        have hBcm := ha.2.2.2.2.2 ⟨a, haf, has⟩
        obtain ⟨z, hz⟩ := hMB
        have h1 := Dim.dim_le_of_isIndependent B MB hB hIB
        have h2 := Link.dim_link_add_one_le B hB z (hMBv z hz)
        have h3 := hc.2 z hz
        exact tensor_subsingleton_right
          ((F5.lowerVanishing_of_isCM B hBcm).2 _ (by omega))
    · -- `BD` has no vertex: `q' = -1` and `H~_{-1}(B) = 0`
      obtain ⟨z, hz⟩ := hMB
      rw [dim_induced_of_not_hasVertex B MBᶜ hB hBD]
      exact tensor_subsingleton_right
        (Var.homology_neg_one_subsingleton B hB ⟨z, hMBv z hz⟩)
  · -- `AD` has no vertex: `p' = -1` and `H~_{-1}(A) = 0`
    obtain ⟨y, hy⟩ := hMA
    rw [dim_induced_of_not_hasVertex A MAᶜ hA hAD]
    exact tensor_subsingleton_left
      (Var.homology_neg_one_subsingleton A hA ⟨y, hMAv y hy⟩)

theorem blockLV_e_not_covered (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hpure : IsPure (blockComplex A B MA MB))
    (hcov : ¬ Covered A B MA MB) : LowerVanishing (blockComplex A B MA MB) := by
  have hb := Dim.blockLV_b A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL
  by_cases hlow : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 1
  · exact blockLV_d_low A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hlow
  · have hd : dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2 := by
      omega
    exact lv_of_high A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd
      (tensor_subsingleton_of_not_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd hcov)

/-- In the covered case the block complex has lower vanishing if and only if
`H~_{p'}(A; ℤ) ⊗_ℤ H~_{q'}(B; ℤ) = 0`, for the dimensions `p'` and `q'` of the parts of `A` and `B` outside `MA` and `MB`. -/
theorem blockLV_e_covered (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) (hcov : Covered A B MA MB) :
    LowerVanishing (blockComplex A B MA MB) ↔
      Subsingleton
        (TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ)))) := by
  obtain ⟨hd, hAD, hBD, -, -⟩ := hcov
  have hconn := Dim.blockLV_c_connected_both A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD
  have hpure := Dim.blockLV_c_pure_of_connected A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hconn
  obtain ⟨-, ⟨eX⟩⟩ := blockLV_d_high A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd
  constructor
  · intro hlv
    have := hlv (dim (blockComplex A B MA MB) - 1) (by omega)
    exact eX.symm.toEquiv.subsingleton
  · intro hT
    exact lv_of_high A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hd hT

/-- The block complex has lower vanishing if and only if the condition `Conn0` holds and, in the covered case,
`H~_{p'}(A; ℤ) ⊗_ℤ H~_{q'}(B; ℤ) = 0`, for the dimensions `p'` and `q'` of the parts of `A` and `B` outside `MA` and `MB`. -/
theorem blockLV_sharp (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B)
    (hMAv : ∀ y ∈ MA, ({y} : Finset VA) ∈ A) (hMBv : ∀ z ∈ MB, ({z} : Finset VB) ∈ B)
    (hMA : MA.Nonempty) (hMB : MB.Nonempty) (hIA : IsIndependent A MA) (hIB : IsIndependent B MB)
    (hL : LinksCM (blockComplex A B MA MB)) :
    LowerVanishing (blockComplex A B MA MB) ↔
      Conn0 A B MA MB ∧
        (Covered A B MA MB →
          Subsingleton
            (TensorProduct ℤ (homology A (dim (induced A MAᶜ))) (homology B (dim (induced B MBᶜ))))) := by
  constructor
  · intro hlv
    have hpure := Dim.blockLV_c_pure_of_lowerVanishing A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hlv
    refine ⟨⟨fun hAD hBD y hy hiso => ?_, fun hAD hBD z hz hiso => ?_⟩, fun hcov =>
      (blockLV_e_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hcov).1 hlv⟩
    · exact Dim.not_isPure_of_isolated_left A B MA MB hA hB hMBv hMB hAD hBD y hy hiso hpure
    · exact Dim.not_isPure_of_isolated_right A B MA MB hA hB hMAv hMA hAD hBD z hz hiso hpure
  · rintro ⟨⟨h0A, h0B⟩, hcovT⟩
    by_cases hAD : HasVertex (induced A MAᶜ)
    · by_cases hBD : HasVertex (induced B MBᶜ)
      · have hconn :=
          Dim.blockLV_c_connected_both A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD
        have hpure :=
          Dim.blockLV_c_pure_of_connected A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hconn
        by_cases hcov : Covered A B MA MB
        · exact (blockLV_e_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hcov).2 (hcovT hcov)
        · exact blockLV_e_not_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure hcov
      · have hconn := (Dim.blockLV_c_connected_iff_left A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL
          hAD hBD).2 (h0A hAD hBD)
        have hpure :=
          Dim.blockLV_c_pure_of_connected A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hconn
        exact blockLV_e_not_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure
          (fun hcov => hBD hcov.2.2.1)
    · by_cases hBD : HasVertex (induced B MBᶜ)
      · have hconn := (Dim.blockLV_c_connected_iff_right A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL
          hAD hBD).2 (h0B hAD hBD)
        have hpure :=
          Dim.blockLV_c_pure_of_connected A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hconn
        exact blockLV_e_not_covered A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hpure
          (fun hcov => hAD hcov.2.1)
      · have hdisc := Dim.blockLV_c_discrete A B MA MB hA hB hMAv hMBv hMA hMB hIA hIB hL hAD hBD
        obtain ⟨y, hy⟩ := hMA
        have hc : toLex (Sum.inl y) ∈ joinFace MA MB :=
          (Struct.mem_joinFace_iff MA MB _).2 (Or.inl ⟨y, hy, rfl⟩)
        exact Var.lowerVanishing_of_dim_le_zero _ (Struct.blockComplex_isComplex A B MA MB hA hB)
          ⟨_, bad_vertex A B MA MB hA hB hMAv hMBv _ hc⟩ hdisc.2.le

end BLV

end F12.Top
