/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5.HomConn

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

/-! ## Small facts about the cap links and the dictionary -/

/-- a cap link is down-closed (a complex if `{c}` is a face, the void `Finset` otherwise). -/
theorem link_dc (hS : CapSubProp V) {Δ : Finset (Finset V)} {C : Finset V} (hΔ : IsComplex Δ)
    (hC0 : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (c : V) (hc : c ∈ C) :
    ∀ s ∈ link Δ {c}, ∀ t, t ⊆ s → t ∈ link Δ {c} := by
  obtain ⟨_, _, h⟩ := hS Δ C hΔ hC0
  obtain ⟨_, h1, h2⟩ := h c hc
  by_cases hc' : ({c} : Finset V) ∈ Δ
  · exact (h1 hc').2
  · intro s hs
    rw [h2 hc'] at hs
    simp at hs

/-- a cycle of `K` (global chains) lies in `supp K ⊓ gradeC V n`. -/
theorem cyc_le {K : Finset (Finset V)} {n : ℤ} {z : Finset V → ℤ} (hz : z ∈ cyc K n) :
    z ∈ supp K ⊓ gradeC V n :=
  (Submodule.mem_inf.1 hz).1

/-- a sum of classes is zero iff the sum of the extended cycles bounds (global chains). -/
theorem sum_mk_eq_zero_iff {K : Finset (Finset V)} {m : ℤ} (hK : HomDictAt K m) {ι : Type}
    [Fintype ι] (x : ι → LinearMap.ker (bd K m (m - 1))) :
    (∑ i, (Submodule.Quotient.mk (x i) : homology K m)) = 0 ↔
      ∑ i, F1.Bridge.extZ K m (x i) ∈ bdy K m := by
  have h1 : (∑ i, (Submodule.Quotient.mk (x i) : homology K m)) =
      Submodule.Quotient.mk (∑ i, x i) := by
    rw [← Submodule.mkQ_apply, map_sum]
    rfl
  rw [h1, hK.mk_eq_zero, Submodule.coe_sum, map_sum]

/-- two classes are equal iff the difference of the extended cycles bounds. -/
theorem mk_eq_mk_iff {K : Finset (Finset V)} {m : ℤ} (hK : HomDictAt K m)
    (x y : LinearMap.ker (bd K m (m - 1))) :
    (Submodule.Quotient.mk x : homology K m) = Submodule.Quotient.mk y ↔
      F1.Bridge.extZ K m x - F1.Bridge.extZ K m y ∈ bdy K m := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, hK.mk_eq_zero, Submodule.coe_sub, map_sub]

/-- (`incl_cap`): then the cycle is `0` and `inclHom` is the zero map. -/
theorem incl_cap (hS : CapSubProp V) (hI : InclDict V) {Δ : Finset (Finset V)} {C : Finset V}
    (hΔ : IsComplex Δ) (hC0 : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (c : V) (hc : c ∈ C) (m : ℤ) (x : LinearMap.ker (bd (link Δ {c}) m (m - 1))) :
    ∃ x' : LinearMap.ker (bd (induced Δ Cᶜ) m (m - 1)),
      F1.Bridge.extZ (induced Δ Cᶜ) m x' = F1.Bridge.extZ (link Δ {c}) m x ∧
        inclHom (link Δ {c}) (induced Δ Cᶜ) m (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk x' := by
  obtain ⟨_, _, h⟩ := hS Δ C hΔ hC0
  obtain ⟨hsub, h1, h2⟩ := h c hc
  by_cases hc' : ({c} : Finset V) ∈ Δ
  · exact hI _ _ (h1 hc') hsub m x
  · have hL := h2 hc'
    refine ⟨0, ?_, ?_⟩
    · have hz : F1.Bridge.extZ (link Δ {c}) m x = 0 := by
        funext s
        have hm := F1.Bridge.extZ_mem (link Δ {c}) m x
        exact (Submodule.mem_inf.1 hm).1 s (by rw [hL]; simp)
      rw [hz, Submodule.coe_zero, map_zero]
    · have hnc : ¬ (IsComplex (link Δ {c}) ∧ link Δ {c} ⊆ induced Δ Cᶜ) := by
        rintro ⟨⟨h0, _⟩, _⟩
        rw [hL] at h0
        simp at h0
      unfold inclHom
      rw [dite_eq_right_of_eq_false (eq_false hnc), LinearMap.zero_apply, Submodule.Quotient.mk_zero]

/-! ## The connecting map -/

section Conn

variable {Δ : Finset (Finset V)} {C : Finset V} {n : ℤ}

/-- the cap coordinate `x ↦ res (L c) (n - 1) (capRestr c (extZ Δ n x))` on the statement's cycles. -/
noncomputable def phi (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) (c : C) :
    LinearMap.ker (bd Δ n (n - 1)) →ₗ[ℤ] LinearMap.ker (bd (link Δ {(c : V)}) (n - 1) (n - 1 - 1)) :=
  LinearMap.codRestrict (LinearMap.ker (bd (link Δ {(c : V)}) (n - 1) (n - 1 - 1)))
    (((res (link Δ {(c : V)}) (n - 1)).comp (capRestr (c : V))).comp
      ((F1.Bridge.extZ Δ n).comp (LinearMap.ker (bd Δ n (n - 1))).subtype))
    (fun x => (hDL c).res_ker _ (CN.restr_cyc _ (hDΔ.ext_cyc x) c))

/-- `extZ (L c) (n - 1) (phi c x) = capRestr c (extZ Δ n x)`. -/
theorem phi_ext (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) (c : C) (x : LinearMap.ker (bd Δ n (n - 1))) :
    F1.Bridge.extZ (link Δ {(c : V)}) (n - 1) (phi hDΔ hDL CN c x) =
      capRestr (c : V) (F1.Bridge.extZ Δ n x) :=
  (hDL c).ext_res _ (cyc_le (CN.restr_cyc _ (hDΔ.ext_cyc x) c))

/-- `δ₀ = Π_c mk ∘ phi c` on the statement's cycles. -/
noncomputable def delta0 (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) :
    LinearMap.ker (bd Δ n (n - 1)) →ₗ[ℤ] ((c : C) → homology (link Δ {(c : V)}) (n - 1)) :=
  LinearMap.pi (fun c : C => (Submodule.mkQ _).comp (phi hDΔ hDL CN c))

theorem delta0_apply (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) (x : LinearMap.ker (bd Δ n (n - 1))) (c : C) :
    delta0 hDΔ hDL CN x c = Submodule.Quotient.mk (phi hDΔ hDL CN c x) :=
  rfl

/-- `δ₀` kills the boundaries. -/
theorem delta0_le (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) :
    (LinearMap.range (bd Δ (n + 1) n)).comap (LinearMap.ker (bd Δ n (n - 1))).subtype ≤
      LinearMap.ker (delta0 hDΔ hDL CN) := by
  intro x hx
  rw [LinearMap.mem_ker]
  funext c
  rw [delta0_apply, Pi.zero_apply, (hDL c).mk_eq_zero, phi_ext]
  have hb : F1.Bridge.extZ Δ n x ∈ bdy Δ n :=
    hDΔ.mk_eq_zero x |>.1 ((Submodule.Quotient.mk_eq_zero _).2 hx)
  exact CN.restr_bdy _ (hDΔ.ext_cyc x) hb c

/-- the connecting map `δ : H~_n(Δ) → Π_c H~_{n-1}(L c)`. All arguments of `Submodule.liftQ` are
explicit: with `_` the elaborator leaves the codomain ring and the `Module ℤ` instance of `homology Δ n`
(`AddCommGroup.toIntModule`, which is `rfl`-equal to `Submodule.Quotient.module`) unassigned and reports a type
mismatch (builds f5-hom-conn-2 / -3). -/
noncomputable def delta (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) :
    homology Δ n →ₗ[ℤ] ((c : C) → homology (link Δ {(c : V)}) (n - 1)) :=
  @Submodule.liftQ ℤ (LinearMap.ker (bd Δ n (n - 1))) _ _ _
    ((LinearMap.range (bd Δ (n + 1) n)).comap (LinearMap.ker (bd Δ n (n - 1))).subtype)
    ℤ ((c : C) → homology (link Δ {(c : V)}) (n - 1)) _ _ _ (RingHom.id ℤ)
    (delta0 hDΔ hDL CN) (delta0_le hDΔ hDL CN)

/-- (the evaluation lemma): `δ (mk x) c = mk (phi c x)`. -/
theorem delta_mk (hDΔ : HomDictAt Δ n) (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1))
    (CN : ConnAt Δ C n) (x : LinearMap.ker (bd Δ n (n - 1))) (c : C) :
    delta hDΔ hDL CN (Submodule.Quotient.mk x) c = Submodule.Quotient.mk (phi hDΔ hDL CN c x) :=
  rfl

/-- `δ (mk x) = 0` iff every cap coordinate of `extZ Δ n x` bounds in its link. -/
theorem delta_mk_eq_zero_iff (hDΔ : HomDictAt Δ n)
    (hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1)) (CN : ConnAt Δ C n)
    (x : LinearMap.ker (bd Δ n (n - 1))) :
    delta hDΔ hDL CN (Submodule.Quotient.mk x) = 0 ↔
      ∀ c : C, capRestr (c : V) (F1.Bridge.extZ Δ n x) ∈ bdy (link Δ {(c : V)}) (n - 1) := by
  constructor
  · intro h c
    have hc := congrFun h c
    rw [delta_mk, Pi.zero_apply, (hDL c).mk_eq_zero, phi_ext] at hc
    exact hc
  · intro h
    funext c
    rw [delta_mk, Pi.zero_apply, (hDL c).mk_eq_zero, phi_ext]
    exact h c

end Conn

/-! ## The export -/

theorem capConnectingProp_of (hS : CapSubProp V) (hD : HomDict V) (hI : InclDict V)
    (hC : ConnChain V) : CapConnectingProp V := by
  intro Δ C hΔ hC0 n
  have hDΔ : HomDictAt Δ n := hD Δ hΔ.2 n
  have hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) (n - 1) :=
    fun c => hD _ (link_dc hS hΔ hC0 c c.2) (n - 1)
  have CN : ConnAt Δ C n := hC Δ C hΔ hC0 n
  obtain ⟨hK0, hK0sub, _⟩ := hS Δ C hΔ hC0
  have hDK0 : HomDictAt (induced Δ Cᶜ) n := hD _ hK0.2 n
  have hDK0' : HomDictAt (induced Δ Cᶜ) (n - 1) := hD _ hK0.2 (n - 1)
  refine ⟨delta hDΔ hDL CN, ?_, ?_⟩
  ·
    apply le_antisymm
    · intro h hh
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      rw [LinearMap.mem_ker, delta_mk_eq_zero_iff] at hh
      obtain ⟨w, hw, hzw⟩ := CN.ker_sub _ (hDΔ.ext_cyc x) hh
      let x0 : LinearMap.ker (bd (induced Δ Cᶜ) n (n - 1)) := ⟨res (induced Δ Cᶜ) n w, hDK0.res_ker w hw⟩
      obtain ⟨x'', hx''1, hx''2⟩ := hI _ _ hK0 hK0sub n x0
      refine ⟨Submodule.Quotient.mk x0, ?_⟩
      rw [hx''2, mk_eq_mk_iff hDΔ, hx''1]
      have hw' : F1.Bridge.extZ (induced Δ Cᶜ) n x0 = w := hDK0.ext_res w (cyc_le hw)
      rw [hw', ← neg_mem_iff, neg_sub]
      exact hzw
    · rintro _ ⟨h0, rfl⟩
      obtain ⟨x0, rfl⟩ := Submodule.Quotient.mk_surjective _ h0
      obtain ⟨x'', hx''1, hx''2⟩ := hI _ _ hK0 hK0sub n x0
      rw [LinearMap.mem_ker, hx''2, delta_mk_eq_zero_iff]
      intro c
      rw [hx''1, CN.restr_base_cyc _ (hDK0.ext_cyc x0) c]
      exact Submodule.zero_mem _
  · -- range δ = ker σ_{n-1}
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      rw [LinearMap.mem_ker]
      choose x' hx'1 hx'2 using fun c : C =>
        incl_cap hS hI hΔ hC0 (c : V) c.2 (n - 1) (phi hDΔ hDL CN c x)
      have hs : capSum Δ C (n - 1) (delta hDΔ hDL CN (Submodule.Quotient.mk x)) =
          ∑ c : C, (Submodule.Quotient.mk (x' c) : homology (induced Δ Cᶜ) (n - 1)) := by
        unfold capSum
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [LinearMap.comp_apply, LinearMap.proj_apply, delta_mk, hx'2]
      rw [hs, sum_mk_eq_zero_iff hDK0']
      have he : ∀ c : C, F1.Bridge.extZ (induced Δ Cᶜ) (n - 1) (x' c) =
          capRestr (c : V) (F1.Bridge.extZ Δ n x) := fun c => by
        rw [hx'1, phi_ext]
      simp only [he]
      exact CN.sum_restr _ (hDΔ.ext_cyc x)
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      choose xc hxc using fun c : C => Submodule.Quotient.mk_surjective _ (f c)
      choose x' hx'1 hx'2 using fun c : C => incl_cap hS hI hΔ hC0 (c : V) c.2 (n - 1) (xc c)
      have hs : capSum Δ C (n - 1) f =
          ∑ c : C, (Submodule.Quotient.mk (x' c) : homology (induced Δ Cᶜ) (n - 1)) := by
        unfold capSum
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [LinearMap.comp_apply, LinearMap.proj_apply, ← hxc c, hx'2]
      rw [hs, sum_mk_eq_zero_iff hDK0'] at hf
      simp only [hx'1] at hf
      obtain ⟨z, hz, hzc⟩ := CN.lift (fun c => F1.Bridge.extZ (link Δ {(c : V)}) (n - 1) (xc c))
        (fun c => (hDL c).ext_cyc (xc c)) hf
      let x : LinearMap.ker (bd Δ n (n - 1)) := ⟨res Δ n z, hDΔ.res_ker z hz⟩
      have hxz : F1.Bridge.extZ Δ n x = z := hDΔ.ext_res z (cyc_le hz)
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      funext c
      rw [delta_mk, ← hxc c, mk_eq_mk_iff (hDL c), phi_ext, hxz]
      exact hzc c

end F5.HomConn
