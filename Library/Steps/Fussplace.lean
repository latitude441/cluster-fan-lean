/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fusscut
public import Library.Steps.Fanplace
public import Library.Steps.Fanperron

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## Part 1 -/
namespace JALL
open PRINTBR Polynomial

section Frm
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

omit [Fintype B] [Finite W] [Group W] in
theorem form_symm (x y : B →₀ ℝ) : Bf x y = Bf y x := F16.Glue.geometricForm_comm (M := M) x y

include cs in
theorem form_eq_zero {x : B →₀ ℝ} (h : Bf x x = 0) : x = 0 := by
  by_contra hx
  exact absurd h (F16.Glue.geometricForm_pos cs x hx).ne'

/-- `y` is orthogonal to `Fix(u)`: `y` is in `V_u`. -/
def Pe (u : W) (y : B →₀ ℝ) : Prop := ∀ x, σ u x = x → Bf y x = 0

omit [Fintype B] [Finite W] in
theorem Pe_sub (u : W) (g : B →₀ ℝ) : Pe cs u (g - σ u g) := by
  intro x hx
  rw [map_sub, LinearMap.sub_apply]
  have := F16.Glue.geometricForm_geometricRepresentation cs u g x
  rw [hx] at this
  rw [this, sub_self]

theorem fix_of_orth {v : W} {g : B →₀ ℝ} (h : ∀ y, Pe cs v y → Bf g y = 0) : σ v g = g := by
  have h1 := h _ (Pe_sub cs v g)
  have h2 := F16.Glue.geometricForm_geometricRepresentation cs v g g
  have h3 : Bf (g - σ v g) (g - σ v g) = 0 := by
    simp only [map_sub, LinearMap.sub_apply] at h1 ⊢
    rw [h2, form_symm (M := M) (σ v g) g]
    linarith
  exact (sub_eq_zero.mp (form_eq_zero cs h3)).symm

/-- `u ≤ z` in the absolute order. -/
def Le (u z : W) : Prop := ℓ u + ℓ (u⁻¹ * z) = ℓ z

theorem le_fix {u z : W} (h : Le cs u z) (x : B →₀ ℝ) : σ z x = x ↔ σ u x = x ∧ σ (u⁻¹ * z) x = x := by
  have h1 := HXP2INTAux.fixSp_eq_inf_of_absOrd cs h
  rw [← mem_fixSp' cs z, h1, Submodule.mem_inf, mem_fixSp', mem_fixSp']

theorem le_sum {u z : W} (h : Le cs u z) (x : B →₀ ℝ) : ∃ f g, σ u f = f ∧ σ (u⁻¹ * z) g = g ∧ x = f + g := by
  have h1 := (fix_split cs (a := u) (b := u⁻¹ * z) (by rw [mul_inv_cancel_left]; exact h.le)).2
  have h2 : x ∈ fixSp cs u ⊔ fixSp cs (u⁻¹ * z) := by rw [h1]; trivial
  obtain ⟨f, hf, g, hg, e⟩ := Submodule.mem_sup.mp h2
  exact ⟨f, g, (mem_fixSp' cs _ _).mp hf, (mem_fixSp' cs _ _).mp hg, e.symm⟩

variable {c : W} (k : (B →₀ ℝ) → (B →₀ ℝ)) (hk : ∀ x, k x - F16.CoxeterSystem.geometricRepresentation cs c (k x) = x)
  (hk' : ∀ g, k (g - F16.CoxeterSystem.geometricRepresentation cs c g) = g)

include hk in
/-- For `u ≤ c` and `x ∈ V_u` the vector `(1-c)⁻¹ x` is fixed by `u⁻¹ c`. -/
theorem k_fix {u : W} (h : Le cs u c) {x : B →₀ ℝ} (hx : Pe cs u x) : σ (u⁻¹ * c) (k x) = k x := by
  set v := u⁻¹ * c with hv
  have hc : c = u * v := by rw [hv, mul_inv_cancel_left]
  set g := k x with hg
  have e : g - σ u (σ v g) = x := by rw [← F16.Glue.geometricRepresentation_mul_apply, ← hc]; exact hk x
  have h1 : ∀ y, Bf (g - σ v g) y = 0 := by
    intro y
    obtain ⟨f, f', hf, hf', rfl⟩ := le_sum cs h y
    rw [map_add, Pe_sub cs v g f' hf', add_zero]
    have h2 := hx f hf
    rw [← e] at h2
    have h3 := F16.Glue.geometricForm_geometricRepresentation cs u (σ v g) f
    rw [hf] at h3
    simp only [map_sub, LinearMap.sub_apply] at h2 ⊢
    rw [← h3]; exact h2
  exact (sub_eq_zero.mp (form_eq_zero cs (h1 _))).symm

/-- The form `E(x,y) = ((1-c)⁻¹ x, y)`. -/
noncomputable def Ek (M : CoxeterMatrix B) (k : (B →₀ ℝ) → (B →₀ ℝ)) (x y : B →₀ ℝ) : ℝ := F16.CoxeterMatrix.geometricForm M (k x) y

include hk in
theorem Ek_zero {u : W} (h : Le cs u c) {x y : B →₀ ℝ} (hx : Pe cs u x) (hy : Pe cs (u⁻¹ * c) y) : Ek M k x y = 0 := by
  unfold Ek
  rw [form_symm]
  exact hy _ (k_fix cs k hk h hx)

include hk' in
/-- If `E(x,y) = 0` for all `x ∈ V_u`, then `y ∈ V_(u⁻¹c)`. -/
theorem Pe_right {u : W} {y : B →₀ ℝ} (h : ∀ x, Pe cs u x → Ek M k x y = 0) : Pe cs (u⁻¹ * c) y := by
  intro f hf
  have e : σ c f = σ u f := by
    conv_lhs => rw [show c = u * (u⁻¹ * c) by group, F16.Glue.geometricRepresentation_mul_apply, hf]
  have h1 := h (f - σ c f) (by rw [e]; exact Pe_sub cs u f)
  unfold Ek at h1
  rw [hk'] at h1
  rw [form_symm]; exact h1

/-- `V_(w)` for `u = v w ≤ c`, `v ≤ u`: from `V_u` and `V_(v⁻¹c)`. -/
theorem Pe_mid {v u : W} (h1 : Le cs v u) (h2 : Le cs u c) (h3 : Le cs v c) {y : B →₀ ℝ} (hu : Pe cs u y) (hv : Pe cs (v⁻¹ * c) y)
    (h4 : Le cs (v⁻¹ * u) (v⁻¹ * c)) : Pe cs (v⁻¹ * u) y := by
  intro f hf
  obtain ⟨f1, f2, e1, e2, rfl⟩ := le_sum cs h3 f
  have e3 := ((le_fix cs h4 f2).mp e2).1
  rw [map_add, e3] at hf
  have e4 : σ (v⁻¹ * u) f1 = f1 := add_right_cancel hf
  rw [map_add, hv f2 e2, hu f1 ((le_fix cs h1 f1).mpr ⟨e1, e4⟩), add_zero]

theorem le_mid {v u : W} (h1 : Le cs v u) (h2 : Le cs u c) : Le cs v c ∧ Le cs (v⁻¹ * u) (v⁻¹ * c) := by
  have hv := (down cs c u h2 v h1).1
  refine ⟨hv, ?_⟩
  unfold Le at *
  have hv' : ℓ v + ℓ (v⁻¹ * c) = ℓ c := hv
  rw [show (v⁻¹ * u)⁻¹ * (v⁻¹ * c) = u⁻¹ * c by group]
  omega

/-- A root in `V_w` gives a reflection below `w`. -/
theorem refl_below {w s : W} {b : B →₀ ℝ} (hb : F16.IsRootReflection cs b s) (h : Pe cs w b) : ℓ (s * w) + 1 = ℓ w := by
  obtain ⟨g, i, hg, hsg⟩ := hb
  have h1 : cs.simple i ∈ ncPar cs (g⁻¹ * w * g⁻¹⁻¹) := by
    intro x hx
    have hx' := (mem_fixSp' cs _ x).mp hx
    rw [mem_fixSp']
    have h2 : σ w (σ g x) = σ g x := by
      have := congrArg (σ g) hx'
      rw [← F16.Glue.geometricRepresentation_mul_apply] at this
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      rwa [show g * (g⁻¹ * w * g⁻¹⁻¹) = w * g by group] at this
    have h3 := h _ h2
    rw [← hg, F16.Glue.geometricForm_geometricRepresentation] at h3
    rw [F16.Glue.geometricRepresentation_simple_apply, h3]; simp
  classical
  have h2 := P2REFLP.unitProof_P2REFLP B W M cs _ i h1
  unfold absOrd at h2
  rw [P2HITRAux.reflLen_simple, cs.inv_simple, show cs.simple i * (g⁻¹ * w * g⁻¹⁻¹) = g⁻¹ * (s * w) * g⁻¹⁻¹ by rw [hsg]; group,
    lenCls cs, lenCls cs] at h2
  omega

include cs in
theorem mem_span_of_orth {ι : Type} (C : Finset ι) (d : ι → (B →₀ ℝ)) {y : B →₀ ℝ} (h : ∀ x, (∀ i ∈ C, Bf (d i) x = 0) → Bf y x = 0) :
    y ∈ Submodule.span ℝ (d '' C) := by
  have hnd : (Bf).Nondegenerate := by
    refine ⟨fun x hx => form_eq_zero cs (hx x), fun x hx => form_eq_zero cs (hx x)⟩
  have hr : LinearMap.IsRefl (Bf) := fun x y h => by rw [form_symm]; exact h
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hr (Submodule.span ℝ (d '' C))]
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  show Bf x y = 0
  rw [form_symm]
  refine h x fun i hi => ?_
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp hx (d i) (Submodule.subset_span ⟨i, hi, rfl⟩)

include hk hk' in
/-- **The Fact of Section 8**: a triangular set of roots in `V_u`, `u ≤ c`, is the frame of an element `v ≤ u`: `ℓ(v)` is its number of elements and
`Fix(v)` is its orthogonal space. -/
theorem frame {ι : Type} [DecidableEq ι] (d : ι → (B →₀ ℝ)) (hd : ∀ i, d i ∈ F16.roots cs) (tm : ι → ℤ) {u : W} (hu : Le cs u c) (n : ℕ) :
    ∀ C : Finset ι, C.card = n → (∀ i ∈ C, Pe cs u (d i)) → (∀ x ∈ C, ∀ y ∈ C, x ≠ y → tm x ≤ tm y → Ek M k (d x) (d y) = 0) →
      ∃ v, Le cs v u ∧ ℓ v = C.card ∧ ∀ x, σ v x = x ↔ ∀ i ∈ C, Bf (d i) x = 0 := by
  induction n with
  | zero =>
    intro C hC _ _
    rw [Finset.card_eq_zero] at hC
    subst hC
    refine ⟨1, by unfold Le; rw [(isLen cs).one, inv_one, one_mul, zero_add], (isLen cs).one, fun x => ?_⟩
    simp [F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    intro C hC hP ht
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image C tm (Finset.card_pos.mp (by omega))
    obtain ⟨v, hv, hlv, hfv⟩ := ih (C.erase m) (by rw [Finset.card_erase_of_mem hm]; omega) (fun i hi => hP i (Finset.mem_of_mem_erase hi))
      (fun x hx y hy => ht x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    obtain ⟨hvc, hmid⟩ := le_mid cs hv hu
    -- `d m ∈ V_(v⁻¹ c)`
    have a1 : Pe cs (v⁻¹ * c) (d m) := by
      refine Pe_right cs k hk' fun x hx => ?_
      have hsp : x ∈ Submodule.span ℝ (d '' (C.erase m)) := mem_span_of_orth cs _ d fun z hz => hx z ((hfv z).mpr hz)
      -- `(k x, d m)` is linear in `x`
      have hkl : ∀ (a b : B →₀ ℝ) (r : ℝ), k (a + r • b) = k a + r • k b := by
        intro a b r
        have : a + r • b = (k a + r • k b) - σ c (k a + r • k b) := by
          rw [map_add, map_smul]
          conv_lhs => rw [← hk a, ← hk b]
          module
        rw [this, hk']
      have hk0 : k 0 = 0 := by have := hk' 0; simpa using this
      unfold Ek
      clear hx
      induction hsp using Submodule.span_induction with
      | mem x hx' =>
        obtain ⟨i, hi, rfl⟩ := hx'
        have hi' := Finset.mem_erase.mp hi
        exact ht i hi'.2 m hm hi'.1 (hmax i hi'.2)
      | zero => rw [hk0]; simp
      | add x y _ _ hx' hy' =>
        have := hkl x y 1
        rw [one_smul, one_smul] at this
        rw [this, map_add, LinearMap.add_apply, hx', hy', add_zero]
      | smul r x _ hx' =>
        have := hkl 0 x r
        rw [zero_add, hk0, zero_add] at this
        rw [this, map_smul, LinearMap.smul_apply, hx', smul_zero]
    have a2 : Pe cs (v⁻¹ * u) (d m) := Pe_mid cs hv hu hvc (hP m hm) a1 hmid
    obtain ⟨s, hs1, hs2, hs3⟩ := rootRefl cs (hd m)
    have a3 := refl_below cs hs2 a2
    have hsi : s⁻¹ = s := hs1.inv
    have ht1 : ℓ s ≤ 1 := F9.Carter.reflLength_le_length cs [s] (List.forall_mem_singleton.mpr hs1) (by simp)
    have b1 := refl_mul_le cs v s
    have b2 := refl_mul_le cs (v * s) (s * (v⁻¹ * u))
    have hss : s * s = 1 := hs1.mul_self
    have e1 : v * s * (s * (v⁻¹ * u)) = u := by rw [mul_assoc, ← mul_assoc s, hss, one_mul]; group
    rw [e1] at b2
    have hv' : ℓ v + ℓ (v⁻¹ * u) = ℓ u := hv
    have hlen : ℓ (v * s) = ℓ v + 1 := by omega
    have hsl : ℓ s = 1 := by omega
    refine ⟨v * s, ?_, ?_, fun x => ?_⟩
    · unfold Le
      rw [show (v * s)⁻¹ * u = s * (v⁻¹ * u) by rw [mul_inv_rev, hsi, mul_assoc], hlen]; omega
    · rw [hlen, hlv, Finset.card_erase_of_mem hm]; omega
    · have h1 := le_fix cs (u := v) (z := v * s) (by unfold Le; rw [inv_mul_cancel_left, hlen, hsl]) x
      rw [h1, inv_mul_cancel_left, hfv]
      have h2 : σ s x = x ↔ Bf (d m) x = 0 := by
        rw [hs3, sub_eq_self, smul_eq_zero]
        constructor
        · rintro (h | h)
          · linarith
          · have := root_norm cs (hd m)
            rw [h] at this; simp at this
        · intro h; left; rw [h, mul_zero]
      rw [h2]
      constructor
      · rintro ⟨h3, h4⟩ i hi
        by_cases him : i = m
        · rw [him]; exact h4
        · exact h3 i (Finset.mem_erase.mpr ⟨him, hi⟩)
      · intro h3
        exact ⟨fun i hi => h3 i (Finset.mem_of_mem_erase hi), h3 m hm⟩

include hk hk' in
/-- An element `u ≤ c` is fixed by its fixed space. -/
theorem le_unique {u u' : W} (h : Le cs u c) (h' : Le cs u' c) (he : ∀ x, σ u x = x ↔ σ u' x = x) : u = u' := by
  have hP : ∀ y, Pe cs u y ↔ Pe cs u' y := fun y => ⟨fun h1 x hx => h1 x ((he x).mpr hx), fun h1 x hx => h1 x ((he x).mp hx)⟩
  have key : ∀ x, σ u x = σ u' x := by
    intro x
    obtain ⟨f, g, hf, hg, rfl⟩ := le_sum cs h x
    have hf' := (he f).mp hf
    have hg' : σ (u'⁻¹ * c) g = g := by
      refine fix_of_orth cs fun y hy => ?_
      have : Pe cs (u⁻¹ * c) y := Pe_right cs k hk' fun x hx => Ek_zero cs k hk h' ((hP x).mp hx) hy
      rw [form_symm]; exact this g hg
    have e1 : σ c g = σ u g := by conv_lhs => rw [show c = u * (u⁻¹ * c) by group, F16.Glue.geometricRepresentation_mul_apply, hg]
    have e2 : σ c g = σ u' g := by conv_lhs => rw [show c = u' * (u'⁻¹ * c) by group, F16.Glue.geometricRepresentation_mul_apply, hg']
    rw [map_add, map_add, hf, hf', ← e1, ← e2]
  have h1 : ∀ x, σ (u'⁻¹ * u) x = x := fun x => by
    rw [F16.Glue.geometricRepresentation_mul_apply, key, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h2 : u'⁻¹ * u = 1 := by
    refine (isLen cs).eq_one _ ?_
    have h3 := carter_dim cs (u'⁻¹ * u)
    have h4 : fixSp cs (u'⁻¹ * u) = ⊤ := by
      rw [Submodule.eq_top_iff']
      exact fun x => (mem_fixSp' cs _ x).mpr (h1 x)
    rw [h4, finrank_top, Module.finrank_finsupp_self] at h3
    omega
  exact (inv_mul_eq_one.mp h2).symm

include hk' in
theorem k_lin (hk0 : ∀ x, k x - F16.CoxeterSystem.geometricRepresentation cs c (k x) = x) (a b : B →₀ ℝ) (r : ℝ) : k (a + r • b) = k a + r • k b := by
  have : a + r • b = (k a + r • k b) - σ c (k a + r • k b) := by
    rw [map_add, map_smul]
    conv_lhs => rw [← hk0 a, ← hk0 b]
    module
  rw [this, hk']

include hk hk' in
/-- `y ∈ V_(v⁻¹u)` if `y ∈ V_u` is `E`-orthogonal on the right to a frame of `v ≤ u`. -/
theorem Pe_second {ι : Type} {d : ι → (B →₀ ℝ)} {v u : W} (hv : Le cs v u) (hu : Le cs u c) {C : Finset ι}
    (hfv : ∀ x, σ v x = x ↔ ∀ i ∈ C, Bf (d i) x = 0) {y : B →₀ ℝ} (hy : Pe cs u y) (h0 : ∀ i ∈ C, Ek M k (d i) y = 0) : Pe cs (v⁻¹ * u) y := by
  obtain ⟨hvc, hmid⟩ := le_mid cs hv hu
  refine Pe_mid cs hv hu hvc hy (Pe_right cs k hk' fun x hx => ?_) hmid
  have hsp : x ∈ Submodule.span ℝ (d '' C) := mem_span_of_orth cs _ d fun z hz => hx z ((hfv z).mpr hz)
  have hk0 : k 0 = 0 := by have := hk' 0; simpa using this
  unfold Ek at h0 ⊢
  clear hx
  induction hsp using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨i, hi, rfl⟩ := hx'
    exact h0 i hi
  | zero => rw [hk0]; simp
  | add x y _ _ hx' hy' =>
    have := k_lin cs k hk' hk x y 1
    rw [one_smul, one_smul] at this
    rw [this, map_add, LinearMap.add_apply, hx', hy', add_zero]
  | smul r x _ hx' =>
    have := k_lin cs k hk' hk 0 x r
    rw [zero_add, hk0, zero_add] at this
    rw [this, map_smul, LinearMap.smul_apply, hx', smul_zero]

include hk in
/-- `x ∈ V_v` if `x ∈ V_u` is `E`-orthogonal on the left to a frame of `v⁻¹u`, `v ≤ u`. -/
theorem Pe_first {ι : Type} {d : ι → (B →₀ ℝ)} {v u : W} (hv : Le cs v u) (hu : Le cs u c) {C : Finset ι}
    (hfw : ∀ x, σ (v⁻¹ * u) x = x ↔ ∀ i ∈ C, Bf (d i) x = 0) {x : B →₀ ℝ} (hx : Pe cs u x) (h0 : ∀ i ∈ C, Ek M k x (d i) = 0) : Pe cs v x := by
  obtain ⟨hvc, hmid⟩ := le_mid cs hv hu
  have h1 := k_fix cs k hk hu hx
  have h2 : σ (v⁻¹ * u) (k x) = k x := (hfw _).mpr fun i hi => by rw [form_symm]; exact h0 i hi
  have h3 : σ (v⁻¹ * c) (k x) = k x := (le_fix cs hmid _).mpr ⟨h2, by rw [show (v⁻¹ * u)⁻¹ * (v⁻¹ * c) = u⁻¹ * c by group]; exact h1⟩
  have h4 : σ c (k x) = σ v (k x) := by
    conv_lhs => rw [show c = v * (v⁻¹ * c) by group, F16.Glue.geometricRepresentation_mul_apply, h3]
  have h5 := hk x
  rw [h4] at h5
  rw [← h5]
  exact Pe_sub cs v (k x)

end Frm
end JALL

/-! ## Part 2 -/
namespace JALL
open PRINTBR Polynomial

section Pl
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def kin (c : W) : (B →₀ ℝ) → (B →₀ ℝ) := Function.invFun fun g => g - F16.CoxeterSystem.geometricRepresentation cs c g

theorem kin_spec {c : W} (h : ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0) :
    (∀ x, kin cs c x - F16.CoxeterSystem.geometricRepresentation cs c (kin cs c x) = x) ∧
      ∀ g, kin cs c (g - F16.CoxeterSystem.geometricRepresentation cs c g) = g := by
  let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - F16.CoxeterSystem.geometricRepresentation cs c
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact h x (sub_eq_zero.mp hx).symm
  have hs : Function.Surjective f := LinearMap.injective_iff_surjective.mp hi
  exact ⟨fun x => Function.rightInverse_invFun hs x, fun g => Function.leftInverse_invFun hi g⟩

/-- places `x` with a time and a root, the shift `x ↦ x[1]` (time `+h`, root `-`), and a family of slices (sets of places) with
Lemma 9 of the source: `E(x,y) ≠ 0` or `E(y,x) ≠ 0`, `x` in the slice, `y` not in it, gives `t_x < t_y`. `E(x,y) = ((1-c)⁻¹ d_x, d_y)`. -/
structure PlaceSys (c : W) where
  X : Type
  tm : X → ℤ
  rt : X → (B →₀ ℝ)
  root : ∀ x, rt x ∈ F16.roots cs
  sh : X ≃ X
  h : ℤ
  h_nonneg : 0 ≤ h
  rt_sh : ∀ x, rt (sh x) = -rt x
  tm_sh : ∀ x, tm (sh x) = tm x + h
  IsSl : Set X → Prop
  sl_sh : ∀ r, IsSl (sh '' r) ↔ IsSl r
  sl_le : ∀ r, IsSl r → r ⊆ sh '' r
  sl_low : ∀ r r', IsSl r → IsSl r' → ∃ s, IsSl s ∧ s ⊆ r ∧ s ⊆ r'
  sl_fin : ∀ r r', IsSl r → IsSl r' → (r' \ r).Finite
  lem9 : ∀ r, IsSl r → ∀ x ∈ r, ∀ y ∉ r, (Ek M (kin cs c) (rt x) (rt y) ≠ 0 ∨ Ek M (kin cs c) (rt y) (rt x) ≠ 0) → tm x < tm y

namespace PlaceSys
variable {cs} {c : W} (P : PlaceSys cs c)

noncomputable def E (x y : P.X) : ℝ := Ek M (kin cs c) (P.rt x) (P.rt y)

/-- The slices. -/
abbrev Sl : Type := {r : Set P.X // P.IsSl r}

/-- The shift `r ↦ r[1]` of the slices. -/
def shS : P.Sl ≃o P.Sl where
  toFun r := ⟨P.sh '' r.1, (P.sl_sh _).mpr r.2⟩
  invFun r := ⟨P.sh ⁻¹' r.1, by rw [← P.sl_sh, Set.image_preimage_eq _ P.sh.surjective]; exact r.2⟩
  left_inv r := Subtype.ext (Set.preimage_image_eq _ P.sh.injective)
  right_inv r := Subtype.ext (Set.image_preimage_eq _ P.sh.surjective)
  map_rel_iff' := Set.image_subset_image_iff P.sh.injective

/-- sets `C`, `D` of places in `r' - r`, `u ≤ c`. -/
def LinP (r r' : P.Sl) (u : W) : Set (Finset P.X × Finset P.X) :=
  {p | Le cs u c ∧ p.1.card = reflLen cs u ∧ p.2.card = reflLen cs u ∧
    (∀ x ∈ p.1, x ∈ r'.1 ∧ x ∉ r.1 ∧ Pe cs u (P.rt x)) ∧ (∀ x ∈ p.2, x ∈ r'.1 ∧ x ∉ r.1 ∧ Pe cs u (P.rt x)) ∧
    (∀ x ∈ p.1, ∀ y ∈ p.1, x ≠ y → P.tm x ≤ P.tm y → P.E x y = 0) ∧ (∀ x ∈ p.2, ∀ y ∈ p.2, x ≠ y → P.tm x ≤ P.tm y → P.E x y = 0) ∧
    (∀ a ∈ p.1, ∀ b ∈ p.2, (P.tm b < P.tm a → P.E b a = 0) ∧ (P.tm a + P.h < P.tm b → P.E a b = 0))}

/-- The pair is CUT at `q`: `E(a,b) = 0` for all `a ∈ C` in `q` and `b ∈ D` not in `q`. -/
def cutP (q : P.Sl) (p : Finset P.X × Finset P.X) : Prop := ∀ a ∈ p.1, ∀ b ∈ p.2, a ∈ q.1 → b ∉ q.1 → P.E a b = 0

open Classical in
noncomputable def loP (q : P.Sl) (p : Finset P.X × Finset P.X) : Finset P.X × Finset P.X := (p.1.filter (· ∈ q.1), p.2.filter (· ∈ q.1))

open Classical in
noncomputable def hiP (q : P.Sl) (p : Finset P.X × Finset P.X) : Finset P.X × Finset P.X := (p.1.filter (· ∉ q.1), p.2.filter (· ∉ q.1))

theorem card_le (hc : ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0) {u : W} (hu : Le cs u c) {C : Finset P.X}
    (hP : ∀ x ∈ C, Pe cs u (P.rt x)) (h1 : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → P.tm x ≤ P.tm y → P.E x y = 0) :
    C.card ≤ reflLen cs u ∧ (C.card = reflLen cs u → ∀ x, F16.CoxeterSystem.geometricRepresentation cs u x = x ↔
      ∀ i ∈ C, F16.CoxeterMatrix.geometricForm M (P.rt i) x = 0) := by
  classical
  obtain ⟨hk, hk'⟩ := kin_spec cs hc
  obtain ⟨v, hv, hlv, hfv⟩ := frame cs (kin cs c) hk hk' P.rt P.root P.tm hu C.card C rfl hP h1
  have hv' : reflLen cs v + reflLen cs (v⁻¹ * u) = reflLen cs u := hv
  refine ⟨by omega, fun h => ?_⟩
  have : v = u := inv_mul_eq_one.mp ((isLen cs).eq_one _ (by omega))
  rw [← this]; exact hfv

/-- **Lemmas 10 and 11 (a) of the source**: a place system for an element `c` that has no fixed vector but `0` gives a cut system. -/
noncomputable def cutSys (hc : ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0) :
    CutSys (reflLen cs) {u | reflLen cs u + reflLen cs (u⁻¹ * c) = reflLen cs c} P.shS where
  Pr := Finset P.X × Finset P.X
  Lin := P.LinP
  cut := P.cutP
  lo := P.loP
  hi := P.hiP
  le_shift r := P.sl_le r.1 r.2
  low q q' := by
    obtain ⟨s, h, h1, h2⟩ := P.sl_low q.1 q'.1 q.2 q'.2
    exact ⟨⟨s, h⟩, h1, h2⟩
  fin r r' u := by
    have hf := P.sl_fin r.1 r'.1 r.2 r'.2
    refine ((hf.toFinset.powerset ×ˢ hf.toFinset.powerset).finite_toSet).subset ?_
    rintro p ⟨-, -, -, h1, h2, -⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset]
    exact ⟨fun x hx => hf.mem_toFinset.mpr ⟨(h1 x hx).1, (h1 x hx).2.1⟩, fun x hx => hf.mem_toFinset.mpr ⟨(h2 x hx).1, (h2 x hx).2.1⟩⟩
  one r r' _ := by
    have : P.LinP r r' 1 = {(∅, ∅)} := by
      ext ⟨C, D⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h1, h2, -⟩
        rw [(isLen cs).one] at h1 h2
        exact ⟨Finset.card_eq_zero.mp h1, Finset.card_eq_zero.mp h2⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨by unfold Le; rw [(isLen cs).one, inv_one, one_mul, zero_add], ?_⟩
        simp [(isLen cs).one]
    rw [this, Set.ncard_singleton]
  elt := by
    rintro r r' u v p ⟨hu, h1, -, h2, -, h3, -⟩ ⟨hv, h1', -, h2', -⟩
    obtain ⟨hk, hk'⟩ := kin_spec cs hc
    have a1 := (P.card_le hc hu (fun x hx => (h2 x hx).2.2) h3).2 h1
    have a2 := (P.card_le hc hv (fun x hx => (h2' x hx).2.2) h3).2 h1'
    exact le_unique cs (kin cs c) hk hk' hu hv fun x => (a1 x).trans (a2 x).symm
  split := by
    classical
    intro r q r' u huN hrq hqr'
    have huc : Le cs u c := huN
    obtain ⟨hk, hk'⟩ := kin_spec cs hc
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨C, D⟩ ⟨⟨hu, hC, hD, lC, lD, l1, l1', l2⟩, hcut⟩
      dsimp only at hC hD lC lD l1 l1' l2
      have sC := Finset.card_filter_add_card_filter_not (s := C) (· ∈ q.1)
      have sD := Finset.card_filter_add_card_filter_not (s := D) (· ∈ q.1)
      obtain ⟨v, hv, hlv, hfv⟩ := frame cs (kin cs c) hk hk' P.rt P.root P.tm hu (C.filter (· ∈ q.1)).card (C.filter (· ∈ q.1)) rfl
        (fun x hx => (lC x (Finset.mem_filter.mp hx).1).2.2)
        (fun x hx y hy => l1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      have hv' : reflLen cs v + reflLen cs (v⁻¹ * u) = reflLen cs u := hv
      have hvc : Le cs v c := (le_mid cs hv hu).1
      have hwc : Le cs (v⁻¹ * u) c := (down cs c u hu v hv).2
      have pC2 : ∀ y ∈ C.filter (· ∉ q.1), Pe cs (v⁻¹ * u) (P.rt y) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        refine Pe_second cs (kin cs c) hk hk' hv hu hfv (lC y hy1).2.2 fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        by_contra h0
        exact h0 (l1 x hx1 y hy1 (by rintro rfl; exact hy2 hx2) (P.lem9 q.1 q.2 x hx2 y hy2 (Or.inl h0)).le)
      have pD2 : ∀ y ∈ D.filter (· ∉ q.1), Pe cs (v⁻¹ * u) (P.rt y) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        refine Pe_second cs (kin cs c) hk hk' hv hu hfv (lD y hy1).2.2 fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact hcut x hx1 y hy1 hx2 hy2
      have cC2 := P.card_le hc hwc pC2 (fun x hx y hy => l1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      have cD2 := P.card_le hc hwc pD2 (fun x hx y hy => l1' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      have hC2 : (C.filter (· ∉ q.1)).card = reflLen cs (v⁻¹ * u) := by omega
      have hfw := cC2.2 hC2
      have pD1 : ∀ y ∈ D.filter (· ∈ q.1), Pe cs v (P.rt y) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        refine Pe_first cs (kin cs c) hk hv hu hfw (lD y hy1).2.2 fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        by_contra h0
        exact h0 ((l2 x hx1 y hy1).1 (P.lem9 q.1 q.2 y hy2 x hx2 (Or.inl h0)))
      have cD1 := P.card_le hc hvc pD1 (fun x hx y hy => l1' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      refine ⟨v, hv, ⟨hvc, hlv.symm, by show (D.filter (· ∈ q.1)).card = _; omega, ?_, ?_, ?_, ?_, ?_⟩, ⟨hwc, hC2, by show (D.filter (· ∉ q.1)).card = _; omega, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact ⟨hx2, (lC x hx1).2.1, fun z hz => by rw [form_symm]; exact (form_symm _ _).trans ((hfv z).mp hz x hx)⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact ⟨hx2, (lD x hx1).2.1, pD1 x hx⟩
      · exact fun x hx y hy => l1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · exact fun x hx y hy => l1' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · exact fun x hx y hy => l2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact ⟨(lC x hx1).1, hx2, pC2 x hx⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact ⟨(lD x hx1).1, hx2, pD2 x hx⟩
      · exact fun x hx y hy => l1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · exact fun x hx y hy => l1' x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · exact fun x hx y hy => l2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · rintro ⟨C, D⟩ - ⟨C', D'⟩ - h
      simp only [loP, hiP, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      rw [Prod.mk.injEq]
      constructor
      · rw [← Finset.filter_union_filter_not_eq (· ∈ q.1) C, h1, h3, Finset.filter_union_filter_not_eq]
      · rw [← Finset.filter_union_filter_not_eq (· ∈ q.1) D, h2, h4, Finset.filter_union_filter_not_eq]
    · rintro ⟨⟨C1, D1⟩, ⟨C2, D2⟩⟩ ⟨v, hv, ⟨hvc, a1, a2, a3, a4, a5, a6, a7⟩, ⟨hwc, b1, b2, b3, b4, b5, b6, b7⟩⟩
      dsimp only at a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7
      obtain ⟨-, hmid⟩ := le_mid cs hv huc
      have hv' : reflLen cs v + reflLen cs (v⁻¹ * u) = reflLen cs u := hv
      have glue : ∀ A1 A2 : Finset P.X, (∀ x ∈ A1, x ∈ q.1) → (∀ x ∈ A2, x ∉ q.1) →
          (A1 ∪ A2).filter (· ∈ q.1) = A1 ∧ (A1 ∪ A2).filter (· ∉ q.1) = A2 ∧ (A1 ∪ A2).card = A1.card + A2.card := by
        intro A1 A2 h1 h2
        refine ⟨?_, ?_, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx' => h2 x hx' (h1 x hx))⟩
        · ext x; simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun h => h.1.resolve_right fun h' => h2 x h' h.2, fun h => ⟨Or.inl h, h1 x h⟩⟩
        · ext x; simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun h => h.1.resolve_left fun h' => h.2 (h1 x h'), fun h => ⟨Or.inr h, h2 x h⟩⟩
      have gC := glue C1 C2 (fun x hx => (a3 x hx).1) (fun x hx => (b3 x hx).2.1)
      have gD := glue D1 D2 (fun x hx => (a4 x hx).1) (fun x hx => (b4 x hx).2.1)
      have z1 : ∀ x y, Pe cs v (P.rt x) → Pe cs (v⁻¹ * u) (P.rt y) → P.E x y = 0 := fun x y hx hy =>
        Ek_zero cs (kin cs c) hk hvc hx fun z hz => hy z ((le_fix cs hmid z).mp hz).1
      have z2 : ∀ x y, x ∈ q.1 → y ∉ q.1 → P.tm y ≤ P.tm x → P.E y x = 0 := by
        intro x y hx hy ht
        by_contra h0
        have := P.lem9 q.1 q.2 x hx y hy (Or.inr h0)
        omega
      have p1 : ∀ y, Pe cs v y → Pe cs u y := fun y hy z hz => hy z ((le_fix cs hv z).mp hz).1
      have p2 : ∀ y, Pe cs (v⁻¹ * u) y → Pe cs u y := fun y hy z hz => hy z ((le_fix cs hv z).mp hz).2
      refine ⟨(C1 ∪ C2, D1 ∪ D2), ⟨⟨huc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · show (C1 ∪ C2).card = _; rw [gC.2.2]; omega
      · show (D1 ∪ D2).card = _; rw [gD.2.2]; omega
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact ⟨hqr' (a3 x h).1, (a3 x h).2.1, p1 _ (a3 x h).2.2⟩
        · exact ⟨(b3 x h).1, fun h' => (b3 x h).2.1 (hrq h'), p2 _ (b3 x h).2.2⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact ⟨hqr' (a4 x h).1, (a4 x h).2.1, p1 _ (a4 x h).2.2⟩
        · exact ⟨(b4 x h).1, fun h' => (b4 x h).2.1 (hrq h'), p2 _ (b4 x h).2.2⟩
      · intro x hx y hy hxy ht
        rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with h' | h'
        · exact a5 x h y h' hxy ht
        · exact z1 x y (a3 x h).2.2 (b3 y h').2.2
        · exact z2 y x (a3 y h').1 (b3 x h).2.1 ht
        · exact b5 x h y h' hxy ht
      · intro x hx y hy hxy ht
        rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with h' | h'
        · exact a6 x h y h' hxy ht
        · exact z1 x y (a4 x h).2.2 (b4 y h').2.2
        · exact z2 y x (a4 y h').1 (b4 x h).2.1 ht
        · exact b6 x h y h' hxy ht
      · intro a ha b hb
        have hh := P.h_nonneg
        rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp hb with h' | h'
        · exact a7 a h b h'
        · exact ⟨fun ht => z2 a b (a3 a h).1 (b4 b h').2.1 ht.le, fun _ => z1 a b (a3 a h).2.2 (b4 b h').2.2⟩
        · exact ⟨fun _ => z1 b a (a4 b h').2.2 (b3 a h).2.2, fun ht => z2 b a (a4 b h').1 (b3 a h).2.1 (by omega)⟩
        · exact b7 a h b h'
      · intro a ha b hb h1 h2
        have ha' : a ∈ C1 := (Finset.mem_union.mp ha).resolve_right fun h => (b3 a h).2.1 h1
        have hb' : b ∈ D2 := (Finset.mem_union.mp hb).resolve_left fun h => h2 (a4 b h).1
        exact z1 a b (a3 a ha').2.2 (b4 b hb').2.2
      · show (P.loP q (C1 ∪ C2, D1 ∪ D2), P.hiP q (C1 ∪ C2, D1 ∪ D2)) = _
        unfold loP hiP
        dsimp only
        rw [gC.1, gC.2.1, gD.1, gD.2.1]
  cut_lo := by
    classical
    rintro r t q r' u ⟨C, D⟩ - hrt htq hqr hp hcut
    constructor
    · intro h a ha b hb
      exact h a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    · intro h a ha b hb h1 h2
      by_cases hb' : b ∈ q.1
      · exact h a (Finset.mem_filter.mpr ⟨ha, htq h1⟩) b (Finset.mem_filter.mpr ⟨hb, hb'⟩) h1 h2
      · exact hcut a ha b hb (htq h1) hb'
  cut_hi := by
    classical
    rintro r t q r' u ⟨C, D⟩ - hrq hqt htr hp hcut
    constructor
    · intro h a ha b hb
      exact h a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    · intro h a ha b hb h1 h2
      have hb' : b ∉ q.1 := fun h3 => h2 (hqt h3)
      by_cases ha' : a ∈ q.1
      · exact hcut a ha b hb ha' hb'
      · exact h a (Finset.mem_filter.mpr ⟨ha, ha'⟩) b (Finset.mem_filter.mpr ⟨hb, hb'⟩) h1 h2
  range := by
    classical
    rintro r r' u ⟨C, D⟩ - ⟨-, hC, -, -, -, -, -, l2⟩ k t h1 h2
    dsimp only at hC l2
    have h3 : ∀ i : Fin k, ∃ a : C, ∃ b ∈ D, a.1 ∈ (t i).1 ∧ b ∉ (t i).1 ∧ P.E a.1 b ≠ 0 := by
      intro i
      have := (h2 i i.2).2.2
      unfold cutP at this
      push_neg at this
      obtain ⟨a, ha, b, hb, e1, e2, e3⟩ := this
      exact ⟨⟨a, ha⟩, b, hb, e1, e2, e3⟩
    choose f g hg e1 e2 e3 using h3
    have hmono : ∀ i j, i < j → j < k → P.sh '' (t i).1 ⊆ (t j).1 := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => intro hj; exact h1 i hj
      | succ j hj ih =>
        intro hk
        exact (ih (by omega)).trans ((P.sl_le _ (t j).2).trans (h1 j hk))
    have hne : ∀ i j : Fin k, i < j → f i ≠ f j := by
      intro i j hij he
      have m1 : P.sh (f i).1 ∈ (t j).1 := hmono i j hij j.2 ⟨_, e1 i, rfl⟩
      have m2 : P.E (P.sh (f i).1) (g j) = -P.E (f j).1 (g j) := by
        obtain ⟨hk, hk'⟩ := kin_spec cs hc
        rw [he]
        unfold PlaceSys.E Ek
        rw [P.rt_sh]
        have := k_lin cs (kin cs c) hk' hk 0 (P.rt (f j).1) (-1)
        have h0 : kin cs c 0 = 0 := by have := hk' 0; simpa using this
        rw [zero_add, h0, zero_add, neg_one_smul, neg_one_smul] at this
        rw [this, map_neg, LinearMap.neg_apply]
      have m3 := P.lem9 _ (t j).2 _ m1 _ (e2 j) (Or.inl (by
        show P.E (P.sh (f i).1) (g j) ≠ 0
        rw [m2]; exact neg_ne_zero.mpr (e3 j)))
      rw [P.tm_sh, he] at m3
      exact e3 j ((l2 _ (f j).2 _ (hg j)).2 m3)
    have hinj : Function.Injective f := by
      intro i j he
      rcases lt_trichotomy i j with h | h | h
      · exact absurd he (hne i j h)
      · exact h
      · exact absurd he.symm (hne j i h)
    have := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_coe, hC] at this
    exact this

/-- A symmetry `g` of the places that shifts the times by a constant and acts on the roots by an element `w` with `E(w x, w y) = E(x,y)`, up to a sign,
carries the linear pairs over `u` to the linear pairs over `w u w⁻¹`. -/
theorem lin_symm (g : P.X ≃ P.X) (δ : ℤ) (hg : ∀ x, P.tm (g x) = P.tm x + δ) (hE : ∀ x y, P.E (g x) (g y) = P.E x y) (w : W)
    (hw : ∀ u, Le cs u c → Le cs (w * u * w⁻¹) c) (hPe : ∀ u x, Pe cs u (P.rt x) → Pe cs (w * u * w⁻¹) (P.rt (g x)))
    {r r' s s' : P.Sl} (hs : s.1 = g '' r.1) (hs' : s'.1 = g '' r'.1) (u : W) :
    (fun p : Finset P.X × Finset P.X => (p.1.map g.toEmbedding, p.2.map g.toEmbedding)) '' P.LinP r r' u ⊆ P.LinP s s' (w * u * w⁻¹) := by
  rintro _ ⟨⟨C, D⟩, ⟨hu, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  have hl : reflLen cs (w * u * w⁻¹) = reflLen cs u := lenCls cs w u
  have mem : ∀ (r : P.Sl) (x : P.X), g x ∈ g '' r.1 ↔ x ∈ r.1 := fun r x => g.injective.mem_set_image
  refine ⟨hw u hu, by show (C.map _).card = _; rw [Finset.card_map, hl, h1], by show (D.map _).card = _; rw [Finset.card_map, hl, h2], ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨by rw [hs']; exact (mem r' y).mpr (h3 y hy).1, by rw [hs]; exact fun h => (h3 y hy).2.1 ((mem r y).mp h), hPe u y (h3 y hy).2.2⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨by rw [hs']; exact (mem r' y).mpr (h4 y hy).1, by rw [hs]; exact fun h => (h4 y hy).2.1 ((mem r y).mp h), hPe u y (h4 y hy).2.2⟩
  · intro x hx y hy hxy ht
    obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y, hy1, rfl⟩ := Finset.mem_map.mp hy
    have ht' : P.tm (g x) ≤ P.tm (g y) := ht
    rw [hg, hg] at ht'
    exact (hE x y).trans (h5 x hx1 y hy1 (fun h => hxy (by rw [h])) (by omega))
  · intro x hx y hy hxy ht
    obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y, hy1, rfl⟩ := Finset.mem_map.mp hy
    have ht' : P.tm (g x) ≤ P.tm (g y) := ht
    rw [hg, hg] at ht'
    exact (hE x y).trans (h6 x hx1 y hy1 (fun h => hxy (by rw [h])) (by omega))
  · intro a ha b hb
    obtain ⟨a, ha1, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b, hb1, rfl⟩ := Finset.mem_map.mp hb
    have h8 := h7 a ha1 b hb1
    constructor
    · intro ht
      have ht' : P.tm (g b) < P.tm (g a) := ht
      rw [hg, hg] at ht'
      exact (hE b a).trans (h8.1 (by omega))
    · intro ht
      have ht' : P.tm (g a) + P.h < P.tm (g b) := ht
      rw [hg, hg] at ht'
      exact (hE a b).trans (h8.2 (by omega))

end PlaceSys
end Pl
end JALL

/-! ## Part 3 -/
namespace JALL
open PRINTBR Polynomial

namespace PlaceSys
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (P : PlaceSys cs c)

/-- `E` is invariant under `(g, w)` if `w` commutes with `c` and `d_(g x) = e w d_x`, `e = 1` or `-1`. -/
theorem E_symm (hc : ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0) (g : P.X ≃ P.X) (w : W) (hcw : c * w = w * c) (e : ℝ) (he : e * e = 1)
    (hr : ∀ x, P.rt (g x) = e • F16.CoxeterSystem.geometricRepresentation cs w (P.rt x)) (x y : P.X) : P.E (g x) (g y) = P.E x y := by
  obtain ⟨hk, hk'⟩ := kin_spec cs hc
  have h0 : kin cs c 0 = 0 := by have := hk' 0; simpa using this
  have h1 : ∀ v, kin cs c (F16.CoxeterSystem.geometricRepresentation cs w v) = F16.CoxeterSystem.geometricRepresentation cs w (kin cs c v) := by
    intro v
    have : F16.CoxeterSystem.geometricRepresentation cs w v = F16.CoxeterSystem.geometricRepresentation cs w (kin cs c v) -
        F16.CoxeterSystem.geometricRepresentation cs c (F16.CoxeterSystem.geometricRepresentation cs w (kin cs c v)) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, hcw, F16.Glue.geometricRepresentation_mul_apply, ← map_sub, hk]
    rw [this, hk']
  have h2 := k_lin cs (kin cs c) hk' hk 0 (F16.CoxeterSystem.geometricRepresentation cs w (P.rt x)) e
  rw [zero_add, h0, zero_add, h1] at h2
  unfold PlaceSys.E Ek
  rw [hr, hr, h2]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [F16.Glue.geometricForm_geometricRepresentation, ← mul_assoc, he, one_mul]

theorem Pe_symm (g : P.X ≃ P.X) (w : W) (e : ℝ) (hr : ∀ x, P.rt (g x) = e • F16.CoxeterSystem.geometricRepresentation cs w (P.rt x)) (u : W) (x : P.X)
    (h : Pe cs u (P.rt x)) : Pe cs (w * u * w⁻¹) (P.rt (g x)) := by
  intro z hz
  rw [hr, map_smul, LinearMap.smul_apply, form_inv' cs, h _ ?_, smul_zero]
  have := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) hz
  rwa [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this

theorem ncard_le (hc : ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0) (g : P.X ≃ P.X) (δ : ℤ) (hg : ∀ x, P.tm (g x) = P.tm x + δ)
    (w : W) (hcw : c * w = w * c) (e : ℝ) (he : e * e = 1) (hr : ∀ x, P.rt (g x) = e • F16.CoxeterSystem.geometricRepresentation cs w (P.rt x))
    {r r' s s' : P.Sl} (hs : s.1 = g '' r.1) (hs' : s'.1 = g '' r'.1) (u : W) : (P.LinP r r' u).ncard ≤ (P.LinP s s' (w * u * w⁻¹)).ncard := by
  have hw : ∀ u, Le cs u c → Le cs (w * u * w⁻¹) c := by
    intro u hu
    have hu' : reflLen cs u + reflLen cs (u⁻¹ * c) = reflLen cs c := hu
    have e1 : (w * u * w⁻¹)⁻¹ * c = w * (u⁻¹ * c) * w⁻¹ := by
      have : w⁻¹ * c = c * w⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hcw, mul_inv_cancel_right]
      simp only [mul_inv_rev, inv_inv, mul_assoc, this]
    show reflLen cs (w * u * w⁻¹) + reflLen cs ((w * u * w⁻¹)⁻¹ * c) = reflLen cs c
    rw [e1, lenCls cs, lenCls cs, hu']
  have h1 := P.lin_symm g δ hg (P.E_symm hc g w hcw e he hr) w hw (P.Pe_symm g w e hr) hs hs' u
  rw [← Set.ncard_image_of_injective (P.LinP r r' u) (f := fun p : Finset P.X × Finset P.X => (p.1.map g.toEmbedding, p.2.map g.toEmbedding)) ?_]
  · exact Set.ncard_le_ncard h1 ((P.cutSys hc).fin s s' _)
  · rintro ⟨C, D⟩ ⟨C', D'⟩ h
    simp only [Prod.mk.injEq, Finset.map_inj] at h
    exact Prod.ext h.1 h.2

/-- The counts are carried by a symmetry. -/
theorem Z_symm (hc : ∀ x, F16.CoxeterSystem.geometricRepresentation cs c x = x → x = 0) (g : P.X ≃ P.X) (δ : ℤ) (hg : ∀ x, P.tm (g x) = P.tm x + δ)
    (w : W) (hcw : c * w = w * c) (e : ℝ) (he : e * e = 1) (hr : ∀ x, P.rt (g x) = e • F16.CoxeterSystem.geometricRepresentation cs w (P.rt x))
    {r r' s s' : P.Sl} (hs : s.1 = g '' r.1) (hs' : s'.1 = g '' r'.1) (u : W) : (P.cutSys hc).Z s s' u = (P.cutSys hc).Z r r' (w⁻¹ * u * w) := by
  have h1 := P.ncard_le hc g δ hg w hcw e he hr hs hs' (w⁻¹ * u * w)
  rw [show w * (w⁻¹ * u * w) * w⁻¹ = u by group] at h1
  have h2 := P.ncard_le hc g.symm (-δ) (fun x => by have := hg (g.symm x); rw [g.apply_symm_apply] at this; omega) w⁻¹
    (by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hcw, mul_inv_cancel_right]) e he (fun x => by
      have := hr (g.symm x)
      rw [g.apply_symm_apply] at this
      rw [this, map_smul, F16.Glue.geometricRepresentation_inv_apply_apply, smul_smul, he, one_smul])
    (r := s) (r' := s') (s := r) (s' := r') (by rw [hs, ← Set.image_comp]; simp) (by rw [hs', ← Set.image_comp]; simp) u
  rw [inv_inv] at h2
  show (((P.LinP s s' u).ncard : ℕ) : ℝ) = (((P.LinP r r' (w⁻¹ * u * w)).ncard : ℕ) : ℝ)
  exact_mod_cast le_antisymm h2 h1

end PlaceSys

/-- A Coxeter element of a finite Coxeter group has no fixed vector but `0`. -/
theorem cox_fix {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {l : List B} (hl : P2BJVP.IsStdWord l)
    (x : B →₀ ℝ) (hx : F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd l) x = x) : x = 0 := by
  classical
  exact fix_cox cs hl x hx

/-- The integer slice `{x : t_x < p}`. -/
def PlaceSys.slice {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {c : W} (P : PlaceSys cs c)
    (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p}) (p : ℕ) : P.Sl := ⟨{x | P.tm x < p}, hsl p⟩

/-- **The first-cut count, relative to a place system.** Lemmas 10, 11 (a), Propositions 12, 13 (a), equation (8.2), Section 13 and Corollary 16 of the source. The number `N(W,m)` is not in the statement.
Hypotheses: `P.h` is the order of `c`, the sets `{t < p}` are slices, `sg` is the shift `(t,i) ↦ (t+2,i)` with `d_(sg x) = c⁻¹ d_x` and the laws below, and Proposition 15 at `s_0`. -/
theorem place_count (lam : TypeFn) (hlam : IsMult lam) : ∃ α ω : TypeFn, IsMult α ∧ IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
      ∀ (l : List B) (hn : l.Nodup) (hmem : ∀ i, i ∈ l) (P : PlaceSys cs (cs.wordProd l)) (sg : P.X ≃ P.X) (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p}),
        P.h = orderOf (cs.wordProd l) → (∀ x, P.tm (sg x) = P.tm x + 2) →
        (∀ x, P.rt (sg x) = F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd l)⁻¹ (P.rt x)) → (∀ x, P.sh (sg x) = sg (P.sh x)) →
        (∀ r, P.IsSl (sg '' r) ↔ P.IsSl r) → (∀ r, P.IsSl r → r ⊆ sg '' r) →
        (∀ u, reflLen cs u + reflLen cs (u⁻¹ * cs.wordProd l) = reflLen cs (cs.wordProd l) →
          (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).U (P.slice hsl 0) (P.shS (P.slice hsl 0)) u = onW cs lam u) →
      ∀ m : ℕ, Fintype.card B ≤ m →
        ∑ p ∈ Finset.range (m * orderOf (cs.wordProd l) + 2),
            (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).Kg (P.slice hsl) (m * orderOf (cs.wordProd l) + 2) p (P.slice hsl p) (cs.wordProd l) =
          rpow (reflLen cs) (onW cs lam) (m + 2 / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l) ∧
        ∑ p ∈ Finset.range (m * orderOf (cs.wordProd l) + 2),
            (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).Kg (P.slice hsl) (m * orderOf (cs.wordProd l) + 2) p (P.slice hsl p) (cs.wordProd l) =
          conv (reflLen cs) (onW cs α) (npow (reflLen cs) (onW cs ω) m) (cs.wordProd l) := by
  obtain ⟨α, ω, hα, hω, hmain⟩ := cut_count lam hlam
  refine ⟨α, ω, hα, hω, ?_⟩
  intro B W i1 i2 i3 i4 M cs hirr l hn hmem P sg hsl hh htm hrt hcomm hS hle hLam m hm
  have hc := cox_fix cs (⟨hn, hmem⟩ : P2BJVP.IsStdWord l)
  let sgS : P.Sl ≃o P.Sl :=
    { toFun := fun r => ⟨sg '' r.1, (hS _).mpr r.2⟩
      invFun := fun r => ⟨sg ⁻¹' r.1, by rw [← hS, Set.image_preimage_eq _ sg.surjective]; exact r.2⟩
      left_inv := fun r => Subtype.ext (Set.preimage_image_eq _ sg.injective)
      right_inv := fun r => Subtype.ext (Set.image_preimage_eq _ sg.surjective)
      map_rel_iff' := Set.image_subset_image_iff sg.injective }
  have himg : ∀ (g : P.X ≃ P.X) (δ : ℕ), (∀ x, P.tm (g x) = P.tm x + δ) → ∀ p : ℕ, g '' (P.slice hsl p).1 = (P.slice hsl (p + δ)).1 := by
    intro g δ hg p
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : P.tm y < p := hy
      show P.tm (g y) < ((p + δ : ℕ) : ℤ)
      rw [hg]; push_cast; omega
    · intro hx
      have hx' : P.tm x < ((p + δ : ℕ) : ℤ) := hx
      refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
      show P.tm (g.symm x) < p
      have := hg (g.symm x)
      rw [g.apply_symm_apply] at this
      push_cast at hx'; omega
  refine hmain B W M cs hirr l hn hmem P.Sl P.shS sgS (P.cutSys hc) (P.slice hsl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hLam m hm
  · intro p q hpq x hx
    have hx' : P.tm x < p := hx
    show P.tm x < q
    have : (p : ℤ) ≤ q := by exact_mod_cast hpq
    omega
  · intro p
    exact Subtype.ext (himg P.sh _ (fun x => by rw [P.tm_sh, hh]) p)
  · intro p
    exact Subtype.ext (himg sg 2 (fun x => by rw [htm]; rfl) p)
  · intro r
    refine Subtype.ext ?_
    show P.sh '' (sg '' r.1) = sg '' (P.sh '' r.1)
    rw [← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr fun x _ => hcomm x
  · intro r
    exact hle r.1 r.2
  · intro r r' _
    funext u
    rw [P.Z_symm hc P.sh P.h P.tm_sh 1 (by rw [mul_one, one_mul]) (-1) (by norm_num) (fun x => by
      rw [P.rt_sh, F16.Glue.geometricRepresentation_one_apply, neg_one_smul]) (r := r) (r' := r') rfl rfl u]
    simp
  · intro r r' _
    funext u
    rw [P.Z_symm hc sg 2 htm (cs.wordProd l)⁻¹ (by group) 1 (by norm_num) (fun x => by rw [hrt, one_smul]) (r := r) (r' := r') rfl rfl u, inv_inv]
    rfl

end JALL

/-! ## Part 4 -/
namespace JALL

/-- The place system whose slices are the sets `{x : t_x < p}` only. Lemma 9 of the source is then trivial. -/
def PlaceSys.ofTime {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (c : W) (X : Type) (tm : X → ℤ) (rt : X → (B →₀ ℝ))
    (root : ∀ x, rt x ∈ F16.roots cs) (sh : X ≃ X) (h : ℤ) (h0 : 0 ≤ h) (rt_sh : ∀ x, rt (sh x) = -rt x) (tm_sh : ∀ x, tm (sh x) = tm x + h)
    (fin : ∀ t, {x | tm x = t}.Finite) : PlaceSys cs c where
  X := X
  tm := tm
  rt := rt
  root := root
  sh := sh
  h := h
  h_nonneg := h0
  rt_sh := rt_sh
  tm_sh := tm_sh
  IsSl r := ∃ p : ℤ, r = {x | tm x < p}
  sl_sh r := by
    have key : ∀ p : ℤ, sh '' {x | tm x < p} = {x | tm x < p + h} := by
      intro p
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : tm y < p := hy
        show tm (sh y) < p + h
        rw [tm_sh]; omega
      · intro hx
        have hx' : tm x < p + h := hx
        refine ⟨sh.symm x, ?_, sh.apply_symm_apply x⟩
        have := tm_sh (sh.symm x)
        rw [sh.apply_symm_apply] at this
        show tm (sh.symm x) < p
        omega
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p - h, sh.injective.image_injective ?_⟩
      rw [hp, key]; simp
    · rintro ⟨p, rfl⟩
      exact ⟨p + h, key p⟩
  sl_le := by
    rintro _ ⟨p, rfl⟩ x hx
    have hx' : tm x < p := hx
    refine ⟨sh.symm x, ?_, sh.apply_symm_apply x⟩
    have := tm_sh (sh.symm x)
    rw [sh.apply_symm_apply] at this
    show tm (sh.symm x) < p
    omega
  sl_low := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨_, ⟨min p q, rfl⟩, fun x hx => lt_of_lt_of_le hx (min_le_left p q), fun x hx => lt_of_lt_of_le hx (min_le_right p q)⟩
  sl_fin := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ((Set.finite_Ico p q).biUnion fun t _ => fin t).subset ?_
    rintro x ⟨h1, h2⟩
    exact Set.mem_biUnion (show tm x ∈ Set.Ico p q from ⟨not_lt.mp h2, h1⟩) rfl
  lem9 := by
    rintro _ ⟨p, rfl⟩ x hx y hy -
    exact lt_of_lt_of_le hx (not_lt.mp hy)

end JALL

/-! ## Part 5 -/
namespace JALL
open F16

/-- **The places of W form a place system** (irreducible W, bipartite Coxeter element): places `(t,i)`, the colour of `i` is the parity of `t`,
root `d_x = F_t α_i`, shift `(t,i)[1] = (t+h, st i)`, `sg (t,i) = (t+2,i)`. -/
theorem exists_places {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M)
    (χ : F16.Bicolouring cs) :
    ∃ (l : List B) (_ : l.Nodup) (_ : ∀ i, i ∈ l) (P : PlaceSys cs (cs.wordProd l)) (sg : P.X ≃ P.X) (f : {x : ℤ × B // FANPLACE.Pl χ x} ≃ P.X),
      (cs.wordProd l = χ.prod true * χ.prod false ∧ (∀ x, P.tm (f x) = x.1.1) ∧ (∀ x, P.rt (f x) = FANPLACE.dd χ x.1)) ∧ (∀ p : ℤ, P.IsSl {x | P.tm x < p}) ∧
      P.h = orderOf (cs.wordProd l) ∧ (∀ x, P.tm (sg x) = P.tm x + 2) ∧
      (∀ x, P.rt (sg x) = F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd l)⁻¹ (P.rt x)) ∧ (∀ x, P.sh (sg x) = sg (P.sh x)) ∧
      (∀ r, P.IsSl (sg '' r) ↔ P.IsSl r) ∧ (∀ r, P.IsSl r → r ⊆ sg '' r) := by
  classical
  obtain ⟨l, hl, hlc⟩ := P2BJVPAux.coxC_std χ
  obtain ⟨st, hst, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have hinv := FANPLACE.st_inv cs hst
  have hc : cs.wordProd l = χ.prod true * χ.prod false := hlc.symm
  have hgam : (cs.wordProd l)⁻¹ = FANPLACE.gam χ := by
    rw [hc, inv_eq_iff_mul_eq_one]
    unfold FANPLACE.gam
    rw [mul_assoc, ← mul_assoc (χ.prod false), HXT190.colour_prod_sq cs χ false, one_mul, HXT190.colour_prod_sq cs χ true]
  have hord : orderOf (cs.wordProd l) = χ.order := by rw [hc]; rfl
  have key : ∀ t : ℤ, ∀ i : B, FANPLACE.Pl χ (t, i) → FANPLACE.Pl χ (t + χ.order, st i) := fun t i h => FANPLACE.pl_h cs χ hM hst h
  have key' : ∀ t : ℤ, ∀ i : B, FANPLACE.Pl χ (t, i) → FANPLACE.Pl χ (t - χ.order, st i) := fun t i h => FANPLACE.pl_hb cs χ hM hst h
  let X : Type := {x : ℤ × B // FANPLACE.Pl χ x}
  let sh : X ≃ X :=
    { toFun := fun x => ⟨(x.1.1 + χ.order, st x.1.2), key _ _ x.2⟩
      invFun := fun x => ⟨(x.1.1 - χ.order, st x.1.2), key' _ _ x.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext (by simp) (hinv x.1.2))
      right_inv := fun x => Subtype.ext (Prod.ext (by simp) (hinv x.1.2)) }
  let sg : X ≃ X :=
    { toFun := fun x => ⟨(x.1.1 + 2, x.1.2), FANPLACE.pl_2 cs χ x.2⟩
      invFun := fun x => ⟨(x.1.1 - 2, x.1.2), by
        have := x.2
        unfold FANPLACE.Pl at this ⊢
        rw [this]; simp only
        rw [show x.1.1 % 2 = (x.1.1 - 2) % 2 by omega]⟩
      left_inv := fun x => Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => Subtype.ext (Prod.ext (by simp) rfl) }
  let P : PlaceSys cs (cs.wordProd l) := PlaceSys.ofTime (cs := cs) (cs.wordProd l) X (fun x => x.1.1) (fun x => FANPLACE.dd χ x.1) (fun x => ⟨_, _, rfl⟩) sh χ.order
    (Int.natCast_nonneg _) (fun x => FANPLACE.dd_h cs χ hM hst x.1) (fun x => rfl) (fun t => by
      refine Set.Finite.of_finite_image (f := fun x : X => x.1.2) (Set.toFinite _) ?_
      intro x hx y hy hxy
      have hx' : x.1.1 = t := hx
      have hy' : y.1.1 = t := hy
      exact Subtype.ext (Prod.ext (hx'.trans hy'.symm) hxy))
  have hsg : ∀ p : ℤ, sg '' {x | x.1.1 < p} = {x | x.1.1 < p + 2} := by
    intro p
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y.1.1 < p := hy
      show y.1.1 + 2 < p + 2
      omega
    · intro hx
      have hx' : x.1.1 < p + 2 := hx
      refine ⟨sg.symm x, ?_, sg.apply_symm_apply x⟩
      show x.1.1 - 2 < p
      omega
  refine ⟨l, hl.1, hl.2, P, sg, Equiv.refl _, ⟨hc, fun x => rfl, fun x => rfl⟩, fun p => ⟨p, rfl⟩, by rw [hord]; rfl, fun x => rfl, fun x => ?_, fun x => ?_, fun r => ?_, ?_⟩
  · rw [hgam]
    exact FANPLACE.dd_2 cs χ x.1
  · exact Subtype.ext (Prod.ext (by show x.1.1 + 2 + (χ.order : ℤ) = x.1.1 + χ.order + 2; ring) rfl)
  · constructor
    · rintro ⟨p, hp⟩
      have hp' : sg '' r = {x : X | x.1.1 < p} := hp
      refine ⟨p - 2, sg.injective.image_injective ?_⟩
      show sg '' r = sg '' {x : X | x.1.1 < p - 2}
      rw [hp', hsg]; simp
    · rintro ⟨p, rfl⟩
      exact ⟨p + 2, hsg p⟩
  · rintro _ ⟨p, rfl⟩ x hx
    have hx' : x.1.1 < p := hx
    refine ⟨sg.symm x, ?_, sg.apply_symm_apply x⟩
    show x.1.1 - 2 < p
    omega

/-- **The first-cut count of W for m >= n, from Proposition 15 at the one slice s_0.** One pair `α`, `ω` for all irreducible W. The places are the
places `(t,i)` of W with the roots `F_t α_i`; `hLam` is Proposition 15 of the source at `s_0 = {t < 0}`. -/
theorem fan_count (lam : TypeFn) (hlam : IsMult lam) : ∃ α ω : TypeFn, IsMult α ∧ IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ χ : F16.Bicolouring cs,
      ∃ (l : List B) (hn : l.Nodup) (hmem : ∀ i, i ∈ l) (P : PlaceSys cs (cs.wordProd l)) (hsl : ∀ p : ℤ, P.IsSl {x | P.tm x < p}) (f : {x : ℤ × B // FANPLACE.Pl χ x} ≃ P.X),
        (cs.wordProd l = χ.prod true * χ.prod false ∧ P.h = χ.order ∧ (∀ x, P.tm (f x) = x.1.1) ∧ (∀ x, P.rt (f x) = FANPLACE.dd χ x.1)) ∧
        ((∀ u, PRINTBR.reflLen cs u + PRINTBR.reflLen cs (u⁻¹ * cs.wordProd l) = PRINTBR.reflLen cs (cs.wordProd l) →
          (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).U (P.slice hsl 0) (P.shS (P.slice hsl 0)) u = onW cs lam u) →
        ∀ m : ℕ, Fintype.card B ≤ m →
          ∑ p ∈ Finset.range (m * χ.order + 2),
              (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).Kg (P.slice hsl) (m * χ.order + 2) p (P.slice hsl p) (cs.wordProd l) =
            rpow (PRINTBR.reflLen cs) (onW cs lam) (m + 2 / (χ.order : ℝ)) (cs.wordProd l) ∧
          ∑ p ∈ Finset.range (m * χ.order + 2),
              (P.cutSys (cox_fix cs ⟨hn, hmem⟩)).Kg (P.slice hsl) (m * χ.order + 2) p (P.slice hsl p) (cs.wordProd l) =
            conv (PRINTBR.reflLen cs) (onW cs α) (npow (PRINTBR.reflLen cs) (onW cs ω) m) (cs.wordProd l)) := by
  obtain ⟨α, ω, hα, hω, hmain⟩ := place_count lam hlam
  refine ⟨α, ω, hα, hω, ?_⟩
  intro B W i1 i2 i3 i4 M cs hirr χ
  obtain ⟨l, hn, hmem, P, sg, f, ⟨hc, h1, h2⟩, hsl, hh, htm, hrt, hcomm, hS, hle⟩ := exists_places cs hirr χ
  have hord : orderOf (cs.wordProd l) = χ.order := by rw [hc]; rfl
  refine ⟨l, hn, hmem, P, hsl, f, ⟨hc, by rw [hh, hord], h1, h2⟩, fun hLam m hm => ?_⟩
  have h := hmain B W M cs hirr l hn hmem P sg hsl hh htm hrt hcomm hS hle hLam m hm
  rw [hord] at h
  exact h

end JALL
