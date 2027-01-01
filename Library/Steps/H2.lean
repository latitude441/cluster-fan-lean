/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Base013.Para
public import Library.Steps.H1
public import Library.Steps.E4a2
public import Library.Steps.G2
public import Library.Steps.F2a
public import Library.Steps.G1k

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace H2

open F26

/-- The induced colouring of `W_K` ("with the induced colouring"): its simple reflection `l` is `s_l`. -/
def resColouring {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (K : Set B) : Bicolouring (F13.Para.paraSystem cs K) where
  colour k := χ.colour k.1
  comm k l hkl := by
    have hc := (χ.comm k.1 l.1 hkl).eq
    show (F13.Para.paraSystem cs K).simple k * (F13.Para.paraSystem cs K).simple l =
      (F13.Para.paraSystem cs K).simple l * (F13.Para.paraSystem cs K).simple k
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
    exact hc

/-- `π(x) = x - ((x, ω_k) / (ω_k, ω_k)) ω_k`. -/
noncomputable def proj {B : Type} [Fintype B] (M : CoxeterMatrix B) (k : B) (x : B →₀ ℝ) : B →₀ ℝ :=
  x - (E1.formP M x (TWM.fundW M k) / E1.formP M (TWM.fundW M k) (TWM.fundW M k)) • TWM.fundW M k

/-- `π⁻¹(Z)` for a set `Z` of vectors of `V_K` (`K →₀ ℝ`, carried into `V` by `Finsupp.mapDomain Subtype.val`, whose
image is `span {α_l : l ∈ K}`). -/
def preimProj {B : Type} [Fintype B] (M : CoxeterMatrix B) (k : B) (K : Set B) (Z : Set (K →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∃ z ∈ Z, Finsupp.mapDomain Subtype.val z = proj M k y}

/-- `N' = {γ ∈ N : γ_k = 0}`, as a set of vectors of `V_K` (`K →₀ ℝ`). -/
def NK {B : Type} (N : Set (B →₀ ℝ)) (K : Set B) : Set (K →₀ ℝ) :=
  {γ' | Finsupp.mapDomain Subtype.val γ' ∈ N}

/--
Then `N'` is co-closed in planes (for `W_K`), and
(a) for a positive root `γ` with `γ_k = 0` (`γ` the image of `γ'`): `Σ_γ = π⁻¹(Σ'_γ)`, and `Σ_γ + ℝ ω_k = Σ_γ`;
(b) if `k = j ∈ J`, `-ω_j ∈ overline(Y)` and `H = {y : (α_j, y) < 0}`, or `k = i ∈ J'`, `ω_i ∈ overline(Y)` and
`H = {y : (α_i, y) > 0}`, then there is a piece `Y'` of `N'` for `W_K` with `Y ∩ H = H ∩ π⁻¹(Y')`, and for `γ` with
`γ_k = 0`: `γ ∈ N^±(Y)` gives `γ ∈ N'^±(Y')`, `γ ∈ N^0(Y)` gives `γ ∈ N'^0(Y')`. -/
def UNIT_H2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (k : B) (K : Set B) [Fintype K],
    K = {l | l ≠ k} → C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    C1.IsCoClosed (F13.Para.paraSystem cs K) (NK N K) ∧
    -- (a)
    (∀ γ' : K →₀ ℝ, Finsupp.mapDomain Subtype.val γ' ∈ positiveRoots cs →
      (∀ y : B →₀ ℝ, y ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ') ↔
        y ∈ preimProj M k K (G2.Wall (resColouring χ K) e γ')) ∧
      (∀ y ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ'), ∀ t : ℝ,
        y + t • TWM.fundW M k ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ'))) ∧
    -- (b)
    (∀ H : Set (B →₀ ℝ),
      ((χ.colour k = e ∧ -TWM.fundW M k ∈ C2.Cl Y ∧ H = {y | E1.formP M (simpleRoot k) y < 0}) ∨
       (χ.colour k = !e ∧ TWM.fundW M k ∈ C2.Cl Y ∧ H = {y | 0 < E1.formP M (simpleRoot k) y})) →
      ∃ Y' : Set (K →₀ ℝ), C2.IsPiece (resColouring χ K) e (NK N K) Y' ∧
        Y ∩ H = H ∩ preimProj M k K Y' ∧
        ∀ γ' : K →₀ ℝ,
          (Finsupp.mapDomain Subtype.val γ' ∈ C2.NPlus χ e N Y →
            γ' ∈ C2.NPlus (resColouring χ K) e (NK N K) Y') ∧
          (Finsupp.mapDomain Subtype.val γ' ∈ C2.NMinus χ e N Y →
            γ' ∈ C2.NMinus (resColouring χ K) e (NK N K) Y') ∧
          (Finsupp.mapDomain Subtype.val γ' ∈ C2.NZero χ e N Y →
            γ' ∈ C2.NZero (resColouring χ K) e (NK N K) Y'))

end H2

namespace HXH2Aux

open F26

section Para

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem isNonneg_map {K : Set B} {γ' : K →₀ ℝ} (h : ∀ i, 0 ≤ γ' i) :
    ∀ b, 0 ≤ (Finsupp.mapDomain Subtype.val γ') b := by
  intro b
  by_cases hb : b ∈ Set.range (Subtype.val : K → B)
  · obtain ⟨a, rfl⟩ := hb
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; exact h a
  · rw [Finsupp.mapDomain_notin_range _ _ hb]

theorem mapDomain_neg' {K : Set B} (x : K →₀ ℝ) :
    Finsupp.mapDomain Subtype.val (-x) = -Finsupp.mapDomain Subtype.val x := by
  have := (Finsupp.lmapDomain ℝ ℝ (Subtype.val : K → B)).map_neg x
  simpa [Finsupp.lmapDomain_apply] using this

theorem hrange_of (k : B) (K : Set B) (hK : K = {l | l ≠ k}) :
    ∀ l : B, l ≠ k ↔ ∃ l' : K, (l' : B) = l := by
  have hmem : ∀ l : B, l ∈ K ↔ l ≠ k := fun l => by rw [hK]; rfl
  intro l; constructor
  · intro h; exact ⟨⟨l, (hmem l).2 h⟩, rfl⟩
  · rintro ⟨l', rfl⟩; exact (hmem _).1 l'.2

theorem pos_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (γ' : K →₀ ℝ) :
    γ' ∈ positiveRoots (F13.Para.paraSystem cs K) ↔
      Finsupp.mapDomain Subtype.val γ' ∈ positiveRoots cs := by
  have hrange := hrange_of k K hK
  have hkn : k ∉ Set.range (Subtype.val : K → B) := by
    rintro ⟨l', hl'⟩; exact ((hrange k).2 ⟨l', hl'⟩) rfl
  have hk0 : (Finsupp.mapDomain Subtype.val γ') k = 0 := Finsupp.mapDomain_notin_range _ _ hkn
  constructor
  · intro h
    have ha : γ' ∈ F16.aPos (F13.Para.paraSystem cs K) := (F16.CpfApi.mem_aPos _ γ').2 (Or.inl h)
    obtain ⟨h1, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) K _ (F13.restrictMatrix M K)
      (F13.Para.paraSystem cs K) (Glue.toF16 (H2.resColouring χ K)) Subtype.val Subtype.val_injective
      (fun _ _ => rfl) (fun _ => rfl)
    have hb := ((h1 (Finsupp.mapDomain Subtype.val γ')).1 ⟨γ', ha, rfl⟩).1
    exact ⟨HXF1CAux.aPos_root hb, isNonneg_map h.2⟩
  · intro h
    obtain ⟨g', hg', hgeq⟩ := HXG1Aux.restrict_pos cs (F13.Para.paraSystem cs K) k Subtype.val
      Subtype.val_injective hrange (fun _ _ => rfl) h hk0
    have : g' = γ' := Finsupp.mapDomain_injective Subtype.val_injective hgeq
    rw [← this]; exact hg'

theorem roots_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (γ' : K →₀ ℝ) :
    γ' ∈ roots (F13.Para.paraSystem cs K) ↔ Finsupp.mapDomain Subtype.val γ' ∈ roots cs := by
  constructor
  · intro h
    rcases HXG1Aux.pos_or_neg h with hp | hn
    · exact ((pos_iff cs χ k K hK γ').1 ⟨h, hp⟩).1
    · have h' : -γ' ∈ positiveRoots (F13.Para.paraSystem cs K) :=
        ⟨(Glue.neg_mem_roots_iff _ _).2 h, hn⟩
      have := ((pos_iff cs χ k K hK (-γ')).1 h').1
      rw [mapDomain_neg'] at this
      exact (Glue.neg_mem_roots_iff _ _).1 this
  · intro h
    rcases HXG1Aux.pos_or_neg h with hp | hn
    · exact ((pos_iff cs χ k K hK γ').2 ⟨h, hp⟩).1
    · have h' : -(Finsupp.mapDomain Subtype.val γ') ∈ positiveRoots cs :=
        ⟨(Glue.neg_mem_roots_iff _ _).2 h, hn⟩
      rw [← mapDomain_neg'] at h'
      have := ((pos_iff cs χ k K hK (-γ')).2 h').1
      exact (Glue.neg_mem_roots_iff _ _).1 this

theorem plane_map (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (Ψ' : Set (K →₀ ℝ))
    (hΨ' : G1.IsPlane (cs := F13.Para.paraSystem cs K) Ψ') :
    ∃ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ ∧
      ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ := by
  obtain ⟨U', hfin, ⟨α, hα, β, hβ, hαU, hβU, hli⟩, rfl⟩ := hΨ'
  let f : (K →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Subtype.val
  have hfinj : Function.Injective f := Finsupp.mapDomain_injective Subtype.val_injective
  have hf : ∀ x, f x = Finsupp.mapDomain Subtype.val x := fun x => Finsupp.lmapDomain_apply _ _ _ _
  refine ⟨{γ | γ ∈ roots cs ∧ γ ∈ U'.map f}, ⟨U'.map f, ?_, ⟨f α, ?_, f β, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [← hfin]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hfinj U')).symm
  · rw [hf]; exact (roots_iff cs χ k K hK α).1 hα
  · rw [hf]; exact (roots_iff cs χ k K hK β).1 hβ
  · exact Submodule.mem_map_of_mem hαU
  · exact Submodule.mem_map_of_mem hβU
  · have := hli.map' f (LinearMap.ker_eq_bot.2 hfinj)
    convert this using 1
    ext i; fin_cases i <;> rfl
  · intro γ
    constructor
    · rintro ⟨hγ, u, hu, rfl⟩
      rw [hf] at hγ
      exact ⟨u, ⟨(roots_iff cs χ k K hK u).2 hγ, hu⟩, hf u⟩
    · rintro ⟨γ', ⟨hγ', hγ'U⟩, rfl⟩
      exact ⟨(roots_iff cs χ k K hK γ').1 hγ', γ', hγ'U, hf γ'⟩

theorem basic_pull (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (Ψ' : Set (K →₀ ℝ)) (Ψ : Set (B →₀ ℝ))
    (hΨ : ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ) (β' : K →₀ ℝ)
    (hb : G1.IsBasic cs Ψ (Finsupp.mapDomain Subtype.val β')) :
    G1.IsBasic (F13.Para.paraSystem cs K) Ψ' β' := by
  classical
  have hinj : Function.Injective (Finsupp.mapDomain (Subtype.val : K → B) : (K →₀ ℝ) → (B →₀ ℝ)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨?_, (pos_iff cs χ k K hK β').2 h2, ?_⟩
  · obtain ⟨g, hg, hgeq⟩ := (hΨ _).1 h1
    rw [← hinj hgeq]; exact hg
  · rintro ⟨T', c', hT', hsum⟩
    apply h3
    refine ⟨T'.image (Finsupp.mapDomain Subtype.val),
      fun β => c' (Function.invFun (Finsupp.mapDomain Subtype.val) β), ?_, ?_⟩
    · intro β hβ
      obtain ⟨β'', hβ'', rfl⟩ := Finset.mem_image.1 hβ
      obtain ⟨a, b, c, d⟩ := hT' β'' hβ''
      refine ⟨(hΨ _).2 ⟨β'', a, rfl⟩, (pos_iff cs χ k K hK β'').1 b, fun h => c (hinj h), ?_⟩
      show 0 ≤ c' (Function.invFun (Finsupp.mapDomain Subtype.val) (Finsupp.mapDomain Subtype.val β''))
      rw [Function.leftInverse_invFun hinj β'']; exact d
    · have hf : ∀ x : K →₀ ℝ, Finsupp.mapDomain (Subtype.val : K → B) x =
          Finsupp.lmapDomain ℝ ℝ (Subtype.val : K → B) x := fun x => rfl
      have hinjOn : Set.InjOn (Finsupp.mapDomain Subtype.val : (K →₀ ℝ) → (B →₀ ℝ)) T' :=
        fun x _ y _ h => hinj h
      rw [Finset.sum_image hinjOn]
      calc Finsupp.mapDomain Subtype.val β'
          = Finsupp.lmapDomain ℝ ℝ Subtype.val (∑ β ∈ T', c' β • β) := by rw [← hsum, hf]
        _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul]
          show _ = c' (Function.invFun (Finsupp.mapDomain Subtype.val) (Finsupp.mapDomain Subtype.val x)) •
            Finsupp.mapDomain Subtype.val x
          rw [Function.leftInverse_invFun hinj x, hf]

theorem coclosed (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (N : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N) :
    C1.IsCoClosed (F13.Para.paraSystem cs K) (H2.NK N K) := by
  refine ⟨fun γ' hγ' => ?_, fun Ψ' γ' hΨ' hγ'N hnb => ?_⟩
  · exact (pos_iff cs χ k K hK γ').2 (hN.1 hγ')
  · obtain ⟨Ψ, hΨ, hΨiff⟩ := plane_map cs χ k K hK Ψ' hΨ'
    obtain ⟨h1, h2, h3⟩ := hnb
    have hnbΨ : G1.IsNonBasic cs Ψ (Finsupp.mapDomain Subtype.val γ') :=
      ⟨(hΨiff _).2 ⟨γ', h1, rfl⟩, (pos_iff cs χ k K hK γ').1 h2,
        fun hb => h3 (basic_pull cs χ k K hK Ψ' Ψ hΨiff γ' hb)⟩
    obtain ⟨β, hβb, hβN⟩ := hN.2 Ψ _ hΨ hγ'N hnbΨ
    obtain ⟨β', hβ'Ψ', rfl⟩ := (hΨiff β).1 hβb.1
    exact ⟨β', basic_pull cs χ k K hK Ψ' Ψ hΨiff β' hβb, hβN⟩

/-! ### part (a) infrastructure -/

theorem formP_map {K : Set B} (a b : K →₀ ℝ) :
    E1.formP M (Finsupp.mapDomain Subtype.val a) (Finsupp.mapDomain Subtype.val b) =
      E1.formP (F13.restrictMatrix M K) a b := by
  unfold E1.formP
  exact congrArg (fun r => 2 * r) (F13.Para.form_embed M K a b)

theorem formP_fund (cs : CoxeterSystem M W) (k : B) (x : B →₀ ℝ) :
    E1.formP M x (TWM.fundW M k) = x k := by
  rw [HXE1Aux.fsymm]; exact HXE1Aux.weight_pair cs k x

theorem formP_sub_smul (x z y : B →₀ ℝ) (t : ℝ) :
    E1.formP M (x - t • z) y = E1.formP M x y - t * E1.formP M z y := by
  unfold E1.formP
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem formP_add_smul (x z y : B →₀ ℝ) (t : ℝ) :
    E1.formP M (x + t • z) y = E1.formP M x y + t * E1.formP M z y := by
  unfold E1.formP
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem fund_pos (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) :
    0 < E1.formP M (TWM.fundW M k) (TWM.fundW M k) := by
  obtain ⟨-, -, -, h4, h5, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hne : TWM.fundW M k ≠ 0 := by
    intro h
    have := HXE1Aux.weight_pair cs k (simpleRoot k)
    rw [h] at this
    simp [E1.formP, simpleRoot] at this
  have h6 := h5 _ hne
  rw [h4] at h6
  linarith

theorem proj_coord (cs : CoxeterSystem M W) (k : B)
    (hpos : 0 < E1.formP M (TWM.fundW M k) (TWM.fundW M k)) (y : B →₀ ℝ) :
    (H2.proj M k y) k = 0 := by
  have h1 := formP_fund cs k y
  have h2 := formP_fund cs k (TWM.fundW M k)
  have hk : TWM.fundW M k k ≠ 0 := by rw [← h2]; exact hpos.ne'
  simp only [H2.proj, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
  field_simp
  ring

theorem proj_add_fund (k : B) (hpos : 0 < E1.formP M (TWM.fundW M k) (TWM.fundW M k))
    (y : B →₀ ℝ) (t : ℝ) : H2.proj M k (y + t • TWM.fundW M k) = H2.proj M k y := by
  have h2 := hpos.ne'
  unfold H2.proj
  rw [formP_add_smul]
  have : (E1.formP M y (TWM.fundW M k) + t * E1.formP M (TWM.fundW M k) (TWM.fundW M k)) /
      E1.formP M (TWM.fundW M k) (TWM.fundW M k) =
      E1.formP M y (TWM.fundW M k) / E1.formP M (TWM.fundW M k) (TWM.fundW M k) + t := by
    field_simp
  rw [this, add_smul]
  abel

/-- the coordinates of `β` on `K` (`β` with `β_k = 0` is the image of `pre K β`). -/
noncomputable def pre (K : Set B) (β : B →₀ ℝ) : K →₀ ℝ :=
  Finsupp.comapDomain Subtype.val β Subtype.val_injective.injOn

theorem pre_spec (k : B) (K : Set B) (hK : K = {l | l ≠ k}) (β : B →₀ ℝ) (hβ : β k = 0) :
    Finsupp.mapDomain Subtype.val (pre K β) = β := by
  have hrange := hrange_of k K hK
  have hsub : ↑β.support ⊆ Set.range (Subtype.val : K → B) := by
    intro b hb
    have : b ≠ k := by
      rintro rfl
      exact (Finsupp.mem_support_iff.1 hb) hβ
    exact (hrange b).1 this
  exact Finsupp.mapDomain_comapDomain (f := (Subtype.val : K → B)) (M := ℝ) Subtype.val_injective β hsub

theorem exists_pre (k : B) (K : Set B) (hK : K = {l | l ≠ k}) (v : B →₀ ℝ) (hv : v k = 0) :
    ∃ z : K →₀ ℝ, Finsupp.mapDomain Subtype.val z = v := ⟨pre K v, pre_spec k K hK v hv⟩

theorem formP_proj (cs : CoxeterSystem M W) (k : B) (γ y : B →₀ ℝ) (hγ : γ k = 0) :
    E1.formP M γ (H2.proj M k y) = E1.formP M γ y := by
  unfold H2.proj
  rw [HXE1Aux.fsymm, formP_sub_smul, HXE1Aux.weight_pair cs k γ, hγ, mul_zero, sub_zero,
    HXE1Aux.fsymm]

theorem basic_push (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (Ψ' : Set (K →₀ ℝ)) (Ψ : Set (B →₀ ℝ))
    (hΨ : ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ) (β' : K →₀ ℝ)
    (hb : G1.IsBasic (F13.Para.paraSystem cs K) Ψ' β') :
    G1.IsBasic cs Ψ (Finsupp.mapDomain Subtype.val β') := by
  classical
  have hinj : Function.Injective (Finsupp.mapDomain (Subtype.val : K → B) : (K →₀ ℝ) → (B →₀ ℝ)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  have hrange := hrange_of k K hK
  have hkn : k ∉ Set.range (Subtype.val : K → B) := by
    rintro ⟨l', hl'⟩; exact ((hrange k).2 ⟨l', hl'⟩) rfl
  have hk0 : (Finsupp.mapDomain Subtype.val β') k = 0 := Finsupp.mapDomain_notin_range _ _ hkn
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨(hΨ _).2 ⟨β', h1, rfl⟩, (pos_iff cs χ k K hK β').1 h2, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  apply h3
  have hk := congrArg (Finsupp.lapply (R := ℝ) k) hsum
  rw [map_sum] at hk
  simp only [map_smul, Finsupp.lapply_apply, smul_eq_mul] at hk
  rw [hk0] at hk
  have hz : ∀ β ∈ T, c β * β k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => mul_nonneg (hT β hβ).2.2.2
      ((hT β hβ).2.1.2 k))).1 hk.symm
  have hmap : ∀ (s : Finset (B →₀ ℝ)) (g : (B →₀ ℝ) → ℝ),
      Finsupp.mapDomain (Subtype.val : K → B) (∑ β ∈ s, g β • pre K β) =
        ∑ β ∈ s, g β • Finsupp.mapDomain (Subtype.val : K → B) (pre K β) := by
    intro s g
    have := map_sum (Finsupp.lmapDomain ℝ ℝ (Subtype.val : K → B)) (fun β => g β • pre K β) s
    simp only [Finsupp.lmapDomain_apply, map_smul] at this
    exact this
  let T₀ := T.filter (fun β => β k = 0)
  have hT0 : ∀ β ∈ T₀, β k = 0 := fun β hβ => (Finset.mem_filter.1 hβ).2
  have hinjOn : Set.InjOn (pre K) (T₀ : Set (B →₀ ℝ)) := by
    intro x hx y hy hxy
    have := congrArg (Finsupp.mapDomain (Subtype.val : K → B)) hxy
    rwa [pre_spec k K hK x (hT0 x hx), pre_spec k K hK y (hT0 y hy)] at this
  refine ⟨T₀.image (pre K), fun β'' => c (Finsupp.mapDomain Subtype.val β''), ?_, ?_⟩
  · intro β'' hβ''
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hβ''
    have hβT := (Finset.mem_filter.1 hβ).1
    have hβk := hT0 β hβ
    obtain ⟨a, b, d, e⟩ := hT β hβT
    have hpre := pre_spec k K hK β hβk
    obtain ⟨g, hg, hgeq⟩ := (hΨ β).1 a
    have hg2 : pre K β = g := hinj (by rw [hpre, hgeq])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg2]; exact hg
    · apply (pos_iff cs χ k K hK _).2; rw [hpre]; exact b
    · intro heq; apply d; rw [← hpre, heq]
    · show 0 ≤ c (Finsupp.mapDomain Subtype.val (pre K β))
      rw [hpre]; exact e
  · apply hinj
    rw [Finset.sum_image hinjOn, hmap]
    calc Finsupp.mapDomain Subtype.val β' = ∑ β ∈ T, c β • β := hsum
      _ = ∑ β ∈ T₀, c β • β := by
          symm
          apply Finset.sum_filter_of_ne
          intro β hβ hne
          by_contra hβk
          apply hne
          have := hz β hβ
          have hc : c β = 0 := by
            rcases mul_eq_zero.1 this with h | h
            · exact h
            · exact absurd h hβk
          rw [hc, zero_smul]
      _ = _ := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          show c β • β = c (Finsupp.mapDomain Subtype.val (pre K β)) • Finsupp.mapDomain Subtype.val (pre K β)
          rw [pre_spec k K hK β (hT0 β hβ)]

end Para

end HXH2Aux

namespace HXH2Aux

open F26

theorem resColouring_bridge {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (K : Set B) : H2.resColouring χ K = G1K.resColouring χ K := rfl

section PartA

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem mapk (k : B) (K : Set B) (hK : K = {l | l ≠ k}) (x : K →₀ ℝ) :
    (Finsupp.mapDomain Subtype.val x) k = 0 := by
  have hrange := hrange_of k K hK
  have hkn : k ∉ Set.range (Subtype.val : K → B) := by
    rintro ⟨l', hl'⟩; exact ((hrange k).2 ⟨l', hl'⟩) rfl
  exact Finsupp.mapDomain_notin_range _ _ hkn

theorem map_inj {K : Set B} {x y : K →₀ ℝ}
    (h : Finsupp.mapDomain Subtype.val x = Finsupp.mapDomain Subtype.val y) : x = y :=
  Finsupp.mapDomain_injective Subtype.val_injective h

theorem map_comb {K : Set B} (c d : ℝ) (x y : K →₀ ℝ) :
    Finsupp.mapDomain Subtype.val (c • x + d • y) =
      c • Finsupp.mapDomain Subtype.val x + d • Finsupp.mapDomain Subtype.val y := by
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]

/-- a plane of `W` in which a root `γ` with `γ_k = 0` is non-basic is the image of a plane of `W_K`. -/
theorem plane_pull (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (Ψ : Set (B →₀ ℝ)) (hΨ : G1.IsPlane (cs := cs) Ψ) (γ : B →₀ ℝ)
    (hγ : G1.IsNonBasic cs Ψ γ) (hγk : γ k = 0) :
    ∃ Ψ' : Set (K →₀ ℝ), G1.IsPlane (cs := F13.Para.paraSystem cs K) Ψ' ∧
      ∀ δ, δ ∈ Ψ ↔ ∃ δ' ∈ Ψ', Finsupp.mapDomain Subtype.val δ' = δ := by
  obtain ⟨β1, β2, hne, hbas, -, -, -, -⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hγ⟩
  have h1 : G1.IsBasic cs Ψ β1 := (hbas β1).2 (Or.inl rfl)
  have h2 : G1.IsBasic cs Ψ β2 := (hbas β2).2 (Or.inr rfl)
  obtain ⟨U, -, -, hΨU⟩ := id hΨ
  have hmem : ∀ x, x ∈ Ψ ↔ x ∈ roots cs ∧ x ∈ U := by
    intro x; rw [hΨU]; rfl
  have hcomb : ∀ δ ∈ Ψ, δ ∈ positiveRoots cs → ∃ a a' : ℝ, δ = a • β1 + a' • β2 := by
    intro δ hδ hδp
    by_cases hb : G1.IsBasic cs Ψ δ
    · rcases (hbas δ).1 hb with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · obtain ⟨a, a', -, -, h⟩ := HXG2Aux.rank2 hΨ ⟨hδ, hδp, hb⟩ h1 h2 (Ne.symm hne)
      exact ⟨a, a', h⟩
  have hcomb2 : ∀ δ ∈ Ψ, ∃ a a' : ℝ, δ = a • β1 + a' • β2 := by
    intro δ hδ
    have hδr := ((hmem δ).1 hδ).1
    rcases HXG1Aux.pos_or_neg hδr with hp | hn
    · exact hcomb δ hδ ⟨hδr, hp⟩
    · have hnr : -δ ∈ roots cs := (Glue.neg_mem_roots_iff _ _).2 hδr
      have hnΨ : -δ ∈ Ψ := (hmem _).2 ⟨hnr, U.neg_mem ((hmem δ).1 hδ).2⟩
      obtain ⟨a, a', h⟩ := hcomb (-δ) hnΨ ⟨hnr, hn⟩
      refine ⟨-a, -a', ?_⟩
      rw [neg_smul, neg_smul, ← neg_add, ← h, neg_neg]
  -- the basic roots have k-coordinate 0
  have hβ1k0 : 0 ≤ β1 k := h1.2.1.2 k
  have hβ2k0 : 0 ≤ β2 k := h2.2.1.2 k
  obtain ⟨a, a', ha, ha', hγeq⟩ := HXG2Aux.rank2 hΨ hγ h1 h2 (Ne.symm hne)
  obtain ⟨b, b', hb, hb', hγeq2⟩ := HXG2Aux.rank2 hΨ hγ h2 h1 hne
  have hk1 := congrArg (fun v : B →₀ ℝ => v k) hγeq
  have hk2 := congrArg (fun v : B →₀ ℝ => v k) hγeq2
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, hγk] at hk1 hk2
  have hβ1k : β1 k = 0 := by nlinarith [mul_nonneg ha' hβ2k0, mul_nonneg hb' hβ1k0]
  have hβ2k : β2 k = 0 := by nlinarith [mul_nonneg ha' hβ2k0, mul_nonneg hb' hβ1k0]
  have hp1 := pre_spec k K hK β1 hβ1k
  have hp2 := pre_spec k K hK β2 hβ2k
  set b1 := pre K β1 with hb1def
  set b2 := pre K β2 with hb2def
  let U' : Submodule ℝ (K →₀ ℝ) := Submodule.span ℝ (Set.range ![b1, b2])
  have hb1U : b1 ∈ U' := Submodule.subset_span ⟨0, by simp⟩
  have hb2U : b2 ∈ U' := Submodule.subset_span ⟨1, by simp⟩
  have hβ1r : β1 ∈ roots cs := ((hmem _).1 h1.1).1
  have hβ2r : β2 ∈ roots cs := ((hmem _).1 h2.1).1
  have hb1r : b1 ∈ roots (F13.Para.paraSystem cs K) := (roots_iff cs χ k K hK b1).2 (by rw [hp1]; exact hβ1r)
  have hb2r : b2 ∈ roots (F13.Para.paraSystem cs K) := (roots_iff cs χ k K hK b2).2 (by rw [hp2]; exact hβ2r)
  have hli : LinearIndependent ℝ ![b1, b2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have := congrArg (Finsupp.mapDomain (Subtype.val : K → B)) hst
    rw [map_comb, hp1, hp2, Finsupp.mapDomain_zero] at this
    exact HXG2Aux.indep h1 h2 (Ne.symm hne) s t this
  have hrank : Module.finrank ℝ U' = 2 := by
    show Module.finrank ℝ (Submodule.span ℝ (Set.range ![b1, b2])) = 2
    have := finrank_span_eq_card hli
    simpa using this
  refine ⟨{δ' | δ' ∈ roots (F13.Para.paraSystem cs K) ∧ δ' ∈ U'},
    ⟨U', hrank, ⟨b1, hb1r, b2, hb2r, hb1U, hb2U, hli⟩, rfl⟩, ?_⟩
  intro δ
  constructor
  · intro hδ
    obtain ⟨c, d, hcd⟩ := hcomb2 δ hδ
    refine ⟨c • b1 + d • b2, ⟨?_, ?_⟩, ?_⟩
    · apply (roots_iff cs χ k K hK _).2
      rw [map_comb, hp1, hp2, ← hcd]; exact ((hmem δ).1 hδ).1
    · exact U'.add_mem (U'.smul_mem c hb1U) (U'.smul_mem d hb2U)
    · rw [map_comb, hp1, hp2, ← hcd]
  · rintro ⟨δ', ⟨hδ'r, hδ'U⟩, rfl⟩
    refine (hmem _).2 ⟨(roots_iff cs χ k K hK δ').1 hδ'r, ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 hδ'U
    rw [← hc, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [map_comb, hp1, hp2]
    exact U.add_mem (U.smul_mem _ ((hmem _).1 h1.1).2) (U.smul_mem _ ((hmem _).1 h2.1).2)

/-- the form `E` of `W_K` is the restriction of `E`. -/
theorem eform_map (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (K : Set B) [Fintype K]
    (x y : K →₀ ℝ) :
    E1.Eform (Glue.toF16 (H2.resColouring χ K)) e x y =
      E1.Eform (Glue.toF16 χ) e (Finsupp.mapDomain Subtype.val x) (Finsupp.mapDomain Subtype.val y) :=
  (E4A2.unitProof_E4A2 B W M cs (Glue.toF16 χ) K _ (F13.restrictMatrix M K)
    (F13.Para.paraSystem cs K) (Glue.toF16 (H2.resColouring χ K)) Subtype.val Subtype.val_injective
    (fun _ _ => rfl) (fun _ => rfl) e).2.1 x y

/-- first basic roots correspond. -/
theorem first_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (Ψ' : Set (K →₀ ℝ)) (Ψ : Set (B →₀ ℝ))
    (hΨ : ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ) (β' : K →₀ ℝ) :
    G2.IsFirst χ e Ψ (Finsupp.mapDomain Subtype.val β') ↔ G2.IsFirst (H2.resColouring χ K) e Ψ' β' := by
  constructor
  · rintro ⟨hb, β2, hb2, hne, hE⟩
    obtain ⟨β2', -, rfl⟩ := (hΨ β2).1 hb2.1
    refine ⟨basic_pull cs χ k K hK Ψ' Ψ hΨ β' hb, β2', basic_pull cs χ k K hK Ψ' Ψ hΨ β2' hb2,
      fun h => hne (by rw [h]), ?_⟩
    rw [eform_map cs χ e K]; exact hE
  · rintro ⟨hb, β2', hb2, hne, hE⟩
    refine ⟨basic_push cs χ k K hK Ψ' Ψ hΨ β' hb, _, basic_push cs χ k K hK Ψ' Ψ hΨ β2' hb2,
      fun h => hne (map_inj h), ?_⟩
    rw [← eform_map cs χ e K]; exact hE

theorem formP_pre (cs : CoxeterSystem M W) (k : B) (K : Set B) (hK : K = {l | l ≠ k})
    (hpos : 0 < E1.formP M (TWM.fundW M k) (TWM.fundW M k)) (x : B →₀ ℝ) (δ' : K →₀ ℝ) :
    E1.formP (F13.restrictMatrix M K) δ' (pre K (H2.proj M k x)) =
      E1.formP M (Finsupp.mapDomain Subtype.val δ') x := by
  rw [← formP_map, pre_spec k K hK _ (proj_coord cs k hpos x), formP_proj cs k _ _ (mapk k K hK δ')]

/-- the wall of `γ = ι γ'` and the wall of `γ'` for `W_K`. -/
theorem wall_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (γ' : K →₀ ℝ) (x : B →₀ ℝ) :
    x ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ') ↔
      pre K (H2.proj M k x) ∈ G2.Wall (H2.resColouring χ K) e γ' := by
  have hpos := fund_pos cs χ e k
  have hf := formP_pre cs k K hK hpos x
  constructor
  · rintro ⟨h0, hw⟩
    refine ⟨by rw [hf]; exact h0, fun Ψ' hΨ' hnb β1' hβ1' => ?_⟩
    obtain ⟨Ψ, hΨ, hΨiff⟩ := plane_map cs χ k K hK Ψ' hΨ'
    obtain ⟨n1, n2, n3⟩ := hnb
    have hnbΨ : G1.IsNonBasic cs Ψ (Finsupp.mapDomain Subtype.val γ') :=
      ⟨(hΨiff _).2 ⟨γ', n1, rfl⟩, (pos_iff cs χ k K hK γ').1 n2,
        fun hb => n3 (basic_pull cs χ k K hK Ψ' Ψ hΨiff γ' hb)⟩
    rw [hf]
    exact hw Ψ hΨ hnbΨ _ ((first_iff cs χ e k K hK Ψ' Ψ hΨiff β1').2 hβ1')
  · rintro ⟨h0, hw⟩
    refine ⟨by rw [← hf]; exact h0, fun Ψ hΨ hnb β1 hβ1 => ?_⟩
    obtain ⟨Ψ', hΨ', hΨiff⟩ := plane_pull cs χ e k K hK Ψ hΨ _ hnb (mapk k K hK γ')
    obtain ⟨β1', -, rfl⟩ := (hΨiff β1).1 hβ1.1.1
    obtain ⟨n1, n2, n3⟩ := hnb
    obtain ⟨g', hg', hgeq⟩ := (hΨiff _).1 n1
    have hgg : g' = γ' := map_inj hgeq
    rw [hgg] at hg'
    have hnb' : G1.IsNonBasic (F13.Para.paraSystem cs K) Ψ' γ' :=
      ⟨hg', (pos_iff cs χ k K hK γ').2 n2, fun hb => n3 (basic_push cs χ k K hK Ψ' Ψ hΨiff γ' hb)⟩
    rw [← hf]
    exact hw Ψ' hΨ' hnb' β1' ((first_iff cs χ e k K hK Ψ' Ψ hΨiff β1').1 hβ1)

theorem preim_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B)
    (hK : K = {l | l ≠ k}) (Z : Set (K →₀ ℝ)) (y : B →₀ ℝ) :
    y ∈ H2.preimProj M k K Z ↔ pre K (H2.proj M k y) ∈ Z := by
  have hpos := fund_pos cs χ e k
  constructor
  · rintro ⟨z, hz, hzeq⟩
    have : z = pre K (H2.proj M k y) := map_inj (by rw [hzeq, pre_spec k K hK _ (proj_coord cs k hpos y)])
    rw [← this]; exact hz
  · intro h
    exact ⟨_, h, pre_spec k K hK _ (proj_coord cs k hpos y)⟩

/-- (a) of the statement. -/
theorem partA (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (γ' : K →₀ ℝ) :
    (∀ y : B →₀ ℝ, y ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ') ↔
        y ∈ H2.preimProj M k K (G2.Wall (H2.resColouring χ K) e γ')) ∧
      (∀ y ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ'), ∀ t : ℝ,
        y + t • TWM.fundW M k ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ')) := by
  have hpos := fund_pos cs χ e k
  refine ⟨fun y => ?_, fun y hy t => ?_⟩
  · rw [preim_iff cs χ e k K hK, wall_iff cs χ e k K hK]
  · refine (wall_iff cs χ e k K hK γ' _).2 ?_
    rw [proj_add_fund k hpos]
    exact (wall_iff cs χ e k K hK γ' y).1 hy

end PartA

end HXH2Aux

namespace HXH2Aux

open F26

section PartB

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem fP_add (x y z : B →₀ ℝ) : E1.formP M x (y + z) = E1.formP M x y + E1.formP M x z := by
  unfold E1.formP
  simp only [map_add]
  ring

theorem fP_smul (x y : B →₀ ℝ) (c : ℝ) : E1.formP M x (c • y) = c * E1.formP M x y := by
  unfold E1.formP
  simp only [map_smul, smul_eq_mul]
  ring

theorem proj_comb (k : B) (a b : B →₀ ℝ) (s t : ℝ) :
    H2.proj M k (s • a + t • b) = s • H2.proj M k a + t • H2.proj M k b := by
  have hl : E1.formP M (s • a + t • b) (TWM.fundW M k) =
      s * E1.formP M a (TWM.fundW M k) + t * E1.formP M b (TWM.fundW M k) := by
    unfold E1.formP
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  unfold H2.proj
  rw [hl]
  ext i
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply]
  ring

theorem proj_fix (cs : CoxeterSystem M W) (k : B) (u : B →₀ ℝ) (hu : u k = 0) : H2.proj M k u = u := by
  unfold H2.proj
  rw [formP_fund cs k u, hu, zero_div, zero_smul, sub_zero]

theorem pre_comb (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B)
    (hK : K = {l | l ≠ k}) (a b : B →₀ ℝ) (s t : ℝ) :
    pre K (H2.proj M k (s • a + t • b)) = s • pre K (H2.proj M k a) + t • pre K (H2.proj M k b) := by
  have hpos := fund_pos cs χ e k
  apply map_inj
  rw [map_comb, pre_spec k K hK _ (proj_coord cs k hpos _), pre_spec k K hK _ (proj_coord cs k hpos _),
    pre_spec k K hK _ (proj_coord cs k hpos _), proj_comb]

theorem pre_map (k : B) (K : Set B) (hK : K = {l | l ≠ k}) (z : K →₀ ℝ) :
    pre K (Finsupp.mapDomain Subtype.val z) = z :=
  map_inj (pre_spec k K hK _ (mapk k K hK z))

theorem seg_cc {X : Type} (A : Set (X → ℝ)) (a b : X →₀ ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (((1 - t) • a + t • b : X →₀ ℝ) : X → ℝ) ∈ A) :
    (b : X → ℝ) ∈ connectedComponentIn A (a : X → ℝ) := by
  let p : ℝ → (X → ℝ) := fun t => (1 - t) • (a : X → ℝ) + t • (b : X → ℝ)
  have hp : Continuous p :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hpre : IsPreconnected (p '' Set.Icc 0 1) := isPreconnected_Icc.image p hp.continuousOn
  have hsub : p '' Set.Icc 0 1 ⊆ A := by
    rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
    show (1 - t) • (a : X → ℝ) + t • (b : X → ℝ) ∈ A
    rw [← Finsupp.coe_smul, ← Finsupp.coe_smul, ← Finsupp.coe_add]
    exact h t h0 h1
  have ha : (a : X → ℝ) ∈ p '' Set.Icc 0 1 := ⟨0, ⟨le_refl _, zero_le_one⟩, by simp [p]⟩
  have hb : (b : X → ℝ) ∈ p '' Set.Icc 0 1 := ⟨1, ⟨zero_le_one, le_refl _⟩, by simp [p]⟩
  exact hpre.subset_connectedComponentIn ha hsub hb

theorem cc_notin {X : Type} (O : Set (X →₀ ℝ)) (c : X → ℝ) (y : X →₀ ℝ)
    (hy : (y : X → ℝ) ∈ connectedComponentIn ((fun z : X →₀ ℝ => (z : X → ℝ)) '' Oᶜ) c) : y ∉ O := by
  obtain ⟨z, hz, hzy⟩ := connectedComponentIn_subset _ _ hy
  have : z = y := DFunLike.coe_injective hzy
  rw [← this]; exact hz

theorem conv_pos (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht1 with h | h
  · subst h; linarith
  · have : 0 < (1 - t) * a := mul_pos (by linarith) ha
    nlinarith [mul_nonneg ht0 hb.le]

theorem exists_small (a : ℝ) : ∃ s : ℝ, 0 < s ∧ 0 < s * a + 1 := by
  refine ⟨1 / (|a| + 1), by positivity, ?_⟩
  have hm : 0 ≤ |a| := abs_nonneg a
  have h2 : -|a| ≤ a := neg_abs_le a
  have hs : 0 < 1 / (|a| + 1) := by positivity
  have h1 : 1 / (|a| + 1) * |a| < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hs.le]

/-- on a point all of whose roots `Ro(y)` have `k`-coordinate 0, `O(N)` and `O(N')` correspond. -/
theorem on_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (N : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N) (y : B →₀ ℝ)
    (hR : ∀ β ∈ G5.Ro χ e y, β k = 0) :
    y ∈ C1.ON χ e N ↔ pre K (H2.proj M k y) ∈ C1.ON (H2.resColouring χ K) e (H2.NK N K) := by
  simp only [C1.ON, Set.mem_iUnion]
  constructor
  · rintro ⟨γ, hγN, hyW⟩
    have hγk : γ k = 0 := hR γ ⟨hN.1 hγN, hyW⟩
    have hp := pre_spec k K hK γ hγk
    refine ⟨pre K γ, ?_, ?_⟩
    · show Finsupp.mapDomain Subtype.val (pre K γ) ∈ N
      rw [hp]; exact hγN
    · rw [← wall_iff cs χ e k K hK, hp]; exact hyW
  · rintro ⟨γ', hγ'N, hW⟩
    exact ⟨_, hγ'N, (wall_iff cs χ e k K hK γ' y).2 hW⟩

theorem wall_shift (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (β y : B →₀ ℝ) (hβ : β k = 0) (c : ℝ) :
    y + c • TWM.fundW M k ∈ G2.Wall χ e β ↔ y ∈ G2.Wall χ e β := by
  have hpos := fund_pos cs χ e k
  rw [← pre_spec k K hK β hβ, wall_iff cs χ e k K hK, wall_iff cs χ e k K hK, proj_add_fund k hpos]

theorem h1a (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (hk : χ.colour k = e)
    (y : B →₀ ℝ) (hy : E1.formP M (simpleRoot k) y < 0) : ∀ β ∈ G5.Ro χ e y, β k = 0 := by
  obtain ⟨S, hSg, t, ht, hyt⟩ := (F2A.unitProof_F2A _ _ _ cs (Glue.toF16 χ) e).1 y
  have hS : G4.IsCarrier χ e y S := ⟨hSg, t, ht, hyt⟩
  exact ((H1.unitProof_H1 B W M cs χ e y S hS).1 k hk).2.1 hy

theorem h1b (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (hk : χ.colour k = !e)
    (y : B →₀ ℝ) (hy : 0 < E1.formP M (simpleRoot k) y) : ∀ β ∈ G5.Ro χ e y, β k = 0 := by
  obtain ⟨S, hSg, t, ht, hyt⟩ := (F2A.unitProof_F2A _ _ _ cs (Glue.toF16 χ) e).1 y
  have hS : G4.IsCarrier χ e y S := ⟨hSg, t, ht, hyt⟩
  exact ((H1.unitProof_H1 B W M cs χ e y S hS).2 k hk).2.1 hy

end PartB

end HXH2Aux

namespace HXH2Aux

open F26

section PartC

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the core of (b), for both cases at once (`σ = -1`: `k ∈ J`, `v = -ω_k`; `σ = 1`: `k ∈ J'`, `v = ω_k`). -/
theorem coreB (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (k : B)
    (K : Set B) [Fintype K] (hK : K = {l | l ≠ k}) (hN : C1.IsCoClosed cs N) (hY : C2.IsPiece χ e N Y)
    (σ : ℝ) (hσ : σ * σ = 1) (hv : σ • TWM.fundW M k ∈ C2.Cl Y) (H : Set (B →₀ ℝ))
    (hH : ∀ y, y ∈ H ↔ 0 < σ * E1.formP M (simpleRoot k) y)
    (hRo : ∀ y ∈ H, ∀ β ∈ G5.Ro χ e y, β k = 0) :
    ∃ Y' : Set (K →₀ ℝ), C2.IsPiece (H2.resColouring χ K) e (H2.NK N K) Y' ∧
      Y ∩ H = H ∩ H2.preimProj M k K Y' ∧
      ∀ γ' : K →₀ ℝ,
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NPlus χ e N Y →
          γ' ∈ C2.NPlus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NMinus χ e N Y →
          γ' ∈ C2.NMinus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NZero χ e N Y →
          γ' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y') := by
  have hpos := fund_pos cs χ e k
  set v := σ • TWM.fundW M k with hvdef
  set α := (simpleRoot k : B →₀ ℝ) with hαdef
  have hαω : E1.formP M α (TWM.fundW M k) = 1 := by
    rw [formP_fund cs k]; simp [hαdef, simpleRoot]
  have fH : ∀ (y : B →₀ ℝ) (T : ℝ), σ * E1.formP M α (y + T • v) = σ * E1.formP M α y + T := by
    intro y T
    rw [fP_add, fP_smul, hvdef, fP_smul, hαω]
    linear_combination T * hσ
  have hTv : ∀ (y : B →₀ ℝ) (T : ℝ), y + T • v = y + (T * σ) • TWM.fundW M k := by
    intro y T; rw [hvdef, smul_smul]
  obtain ⟨-, -, hcone, -, -, hadd, -, -, -, hd2, -, -, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  have hcl_add : ∀ y ∈ C2.Cl Y, ∀ T : ℝ, 0 ≤ T → y + T • v ∈ C2.Cl Y := by
    intro y hy T hT
    obtain ⟨h1, h2⟩ := (hd2 v).1 hv
    obtain ⟨g1, g2⟩ := (hd2 y).1 hy
    refine (hd2 _).2 ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · rw [fP_add, fP_smul]; exact add_nonneg (g1 γ hγ) (mul_nonneg hT (h1 γ hγ))
    · rw [fP_add, fP_smul]; nlinarith [g2 γ hγ, h2 γ hγ]
  have hcl_smul : ∀ T : ℝ, 0 ≤ T → T • v ∈ C2.Cl Y := by
    intro T hT
    obtain ⟨h1, h2⟩ := (hd2 v).1 hv
    refine (hd2 _).2 ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · rw [fP_smul]; exact mul_nonneg hT (h1 γ hγ)
    · rw [fP_smul]; nlinarith [h2 γ hγ]
  have hbig : ∀ y : B →₀ ℝ, ∃ T : ℝ, 0 ≤ T ∧ y + T • v ∈ H := by
    intro y
    refine ⟨|σ * E1.formP M α y| + 1, by positivity, ?_⟩
    rw [hH, fH]
    have := neg_abs_le (σ * E1.formP M α y)
    linarith
  obtain ⟨x0, hx0, hYeq⟩ := hY
  set A := (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ with hAdef
  have memY : ∀ y, y ∈ Y ↔ (y : B → ℝ) ∈ connectedComponentIn A (x0 : B → ℝ) := by
    intro y; rw [hYeq]; rfl
  have hx0Y : x0 ∈ Y := (memY x0).2 (mem_connectedComponentIn ⟨x0, hx0, rfl⟩)
  have hYO : ∀ y ∈ Y, y ∉ C1.ON χ e N := fun y hy => cc_notin _ _ y ((memY y).1 hy)
  have hconvY := (C1.unitProof_C1 B W M cs χ e N hN x0 hx0).2
  have convY : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • y1 + t • y2 ∈ Y := by
    intro y1 h1 y2 h2 t ht0 ht1
    rw [memY, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul]
    exact hconvY ((memY _).1 h1) ((memY _).1 h2) (by linarith) ht0 (by ring)
  have convH : ∀ y1 ∈ H, ∀ y2 ∈ H, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • y1 + t • y2 ∈ H := by
    intro y1 h1 y2 h2 t ht0 ht1
    rw [hH] at h1 h2 ⊢
    rw [fP_add, fP_smul, fP_smul]
    have := conv_pos _ _ t h1 h2 ht0 ht1
    linarith
  -- a point y0 of Y ∩ H
  obtain ⟨s0, hs0, hs0'⟩ := exists_small (σ * E1.formP M α x0)
  set y0 := s0 • x0 + (1 : ℝ) • v with hy0def
  have hy0Y : y0 ∈ Y := hadd _ (hcone x0 hx0Y s0 hs0) _ (hcl_smul 1 zero_le_one)
  have hy0H : y0 ∈ H := by
    rw [hH, fH, fP_smul]; linarith
  set x0' := pre K (H2.proj M k y0) with hx0'def
  have hNK := coclosed cs χ k K hK N hN
  have hx0' : x0' ∉ C1.ON (H2.resColouring χ K) e (H2.NK N K) := fun h =>
    hYO y0 hy0Y ((on_iff cs χ e k K hK N hN y0 (hRo y0 hy0H)).2 h)
  set A' := (fun z : K →₀ ℝ => (z : K → ℝ)) '' (C1.ON (H2.resColouring χ K) e (H2.NK N K))ᶜ with hA'def
  have hconvY' := (C1.unitProof_C1 K _ _ (F13.Para.paraSystem cs K) (H2.resColouring χ K) e (H2.NK N K)
    hNK x0' hx0').2
  have hx0'C : (x0' : K → ℝ) ∈ connectedComponentIn A' (x0' : K → ℝ) :=
    mem_connectedComponentIn ⟨x0', hx0', rfl⟩
  have hYH : ∀ y, (y ∈ Y ∧ y ∈ H) ↔
      (y ∈ H ∧ ((pre K (H2.proj M k y) : K →₀ ℝ) : K → ℝ) ∈ connectedComponentIn A' (x0' : K → ℝ)) := by
    intro y
    constructor
    · rintro ⟨hyY, hyH⟩
      refine ⟨hyH, seg_cc A' x0' _ fun t ht0 ht1 => ⟨_, ?_, rfl⟩⟩
      have hw := convY y0 hy0Y y hyY t ht0 ht1
      have hwH := convH y0 hy0H y hyH t ht0 ht1
      rw [hx0'def, ← pre_comb cs χ e k K hK]
      exact fun h => hYO _ hw ((on_iff cs χ e k K hK N hN _ (hRo _ hwH)).2 h)
    · rintro ⟨hyH, hyC⟩
      refine ⟨?_, hyH⟩
      have hseg : (y : B → ℝ) ∈ connectedComponentIn A (y0 : B → ℝ) := by
        refine seg_cc A y0 y fun t ht0 ht1 => ⟨_, ?_, rfl⟩
        have hwH := convH y0 hy0H y hyH t ht0 ht1
        intro hwO
        have h1 := (on_iff cs χ e k K hK N hN _ (hRo _ hwH)).1 hwO
        rw [pre_comb cs χ e k K hK] at h1
        have hc : (((1 - t) • x0' + t • pre K (H2.proj M k y) : K →₀ ℝ) : K → ℝ) ∈
            connectedComponentIn A' (x0' : K → ℝ) := by
          rw [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul]
          exact hconvY' hx0'C hyC (by linarith) ht0 (by ring)
        exact cc_notin _ _ _ hc h1
      rw [memY, connectedComponentIn_eq ((memY y0).1 hy0Y)]
      exact hseg
  have hlift : ∀ z' : K →₀ ℝ, (z' : K → ℝ) ∈ connectedComponentIn A' (x0' : K → ℝ) →
      ∃ x, x ∈ Y ∧ pre K (H2.proj M k x) = z' := by
    intro z' hz'
    obtain ⟨T, hT, hTH⟩ := hbig (Finsupp.mapDomain Subtype.val z')
    have hpre : pre K (H2.proj M k (Finsupp.mapDomain Subtype.val z' + T • v)) = z' := by
      rw [hTv, proj_add_fund k hpos, proj_fix cs k _ (mapk k K hK z'), pre_map k K hK]
    exact ⟨_, ((hYH _).2 ⟨hTH, by rw [hpre]; exact hz'⟩).1, hpre⟩
  have hGen : ∀ γ' : K →₀ ℝ, ∀ y ∈ C2.Cl Y, C2.IsGeneric χ e (Finsupp.mapDomain Subtype.val γ') y →
      ∃ y' ∈ C2.Cl {y : K →₀ ℝ | (y : K → ℝ) ∈ connectedComponentIn A' (x0' : K → ℝ)},
        C2.IsGeneric (H2.resColouring χ K) e γ' y' := by
    intro γ' y hyCl hgen
    obtain ⟨T, hT, hTH⟩ := hbig y
    have hy1Cl : y + T • v ∈ C2.Cl Y := hcl_add y hyCl T hT
    have hRo1 : G5.Ro χ e (y + T • v) = {Finsupp.mapDomain Subtype.val γ'} := by
      rw [← hgen]
      ext β
      constructor
      · rintro ⟨hβp, hβW⟩
        have hβk := hRo _ hTH β ⟨hβp, hβW⟩
        refine ⟨hβp, ?_⟩
        rw [hTv, wall_shift cs χ e k K hK β y hβk] at hβW
        exact hβW
      · rintro ⟨hβp, hβW⟩
        have hβ : β = Finsupp.mapDomain Subtype.val γ' := by
          have : β ∈ G5.Ro χ e y := ⟨hβp, hβW⟩
          rw [hgen] at this; exact this
        refine ⟨hβp, ?_⟩
        rw [hTv, wall_shift cs χ e k K hK β y (by rw [hβ]; exact mapk k K hK γ')]
        exact hβW
    refine ⟨pre K (H2.proj M k (y + T • v)), fun ε hε => ?_, ?_⟩
    · have hS : 0 ≤ ∑ i : K, |(pre K (H2.proj M k y0)) i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS1 : ∑ i : K, |(pre K (H2.proj M k y0)) i| + 1 ≠ 0 := by linarith
      obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ε / (∑ i : K, |(pre K (H2.proj M k y0)) i| + 1) := ⟨_, rfl⟩
      have hs : 0 < s := by rw [hsdef]; positivity
      have hsS : s * (∑ i : K, |(pre K (H2.proj M k y0)) i| + 1) = ε := by
        rw [hsdef, div_mul_cancel₀ ε hS1]
      have hu : s • y0 + (1 : ℝ) • (y + T • v) ∈ Y :=
        hadd _ (hcone y0 hy0Y s hs) _ (by rw [one_smul]; exact hy1Cl)
      have huH : s • y0 + (1 : ℝ) • (y + T • v) ∈ H := by
        rw [hH, fP_add, fP_smul, fP_smul, one_mul]
        have h0 := (hH y0).1 hy0H
        have h1 := (hH _).1 hTH
        nlinarith [mul_pos hs h0]
      refine ⟨pre K (H2.proj M k (s • y0 + (1 : ℝ) • (y + T • v))), ((hYH _).1 ⟨hu, huH⟩).2, fun i => ?_⟩
      rw [pre_comb cs χ e k K hK]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        Finsupp.add_apply, Finsupp.smul_apply]
      have hle : |(pre K (H2.proj M k y0)) i| ≤ ∑ i : K, |(pre K (H2.proj M k y0)) i| :=
        Finset.single_le_sum (f := fun j => |(pre K (H2.proj M k y0)) j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hs]
      nlinarith [mul_le_mul_of_nonneg_left hle hs.le]
    · show G5.Ro (H2.resColouring χ K) e (pre K (H2.proj M k (y + T • v))) = {γ'}
      ext δ'
      have key : δ' ∈ G5.Ro (H2.resColouring χ K) e (pre K (H2.proj M k (y + T • v))) ↔
          Finsupp.mapDomain Subtype.val δ' ∈ G5.Ro χ e (y + T • v) := by
        show (_ ∧ _) ↔ (_ ∧ _)
        rw [pos_iff cs χ k K hK, wall_iff cs χ e k K hK]
      rw [key, hRo1, Set.mem_singleton_iff, Set.mem_singleton_iff]
      exact ⟨map_inj, fun h => by rw [h]⟩
  refine ⟨{y : K →₀ ℝ | (y : K → ℝ) ∈ connectedComponentIn A' (x0' : K → ℝ)}, ⟨x0', hx0', rfl⟩, ?_, ?_⟩
  · ext y
    rw [Set.mem_inter_iff, Set.mem_inter_iff, preim_iff cs χ e k K hK]
    exact hYH y
  · intro γ'
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hγN, ⟨y, hyCl, hgen⟩, hsgn⟩
      refine ⟨hγN, hGen γ' y hyCl hgen, fun z' hz' => ?_⟩
      obtain ⟨x, hxY, hxz⟩ := hlift z' hz'
      rw [← hxz, formP_pre cs k K hK hpos]
      exact hsgn x hxY
    · rintro ⟨hγN, ⟨y, hyCl, hgen⟩, hsgn⟩
      refine ⟨hγN, hGen γ' y hyCl hgen, fun z' hz' => ?_⟩
      obtain ⟨x, hxY, hxz⟩ := hlift z' hz'
      rw [← hxz, formP_pre cs k K hK hpos]
      exact hsgn x hxY
    · rintro ⟨hγp, hγN, y, hyY, hyW⟩
      obtain ⟨T, hT, hTH⟩ := hbig y
      have hy1Y : y + T • v ∈ Y := hadd y hyY _ (hcl_smul T hT)
      refine ⟨(pos_iff cs χ k K hK γ').2 hγp, hγN, pre K (H2.proj M k (y + T • v)),
        ((hYH _).1 ⟨hy1Y, hTH⟩).2, ?_⟩
      rw [← wall_iff cs χ e k K hK, hTv]
      exact (partA cs χ e k K hK γ').2 y hyW (T * σ)

end PartC

end HXH2Aux

theorem H2.unitProof_H2 : H2.UNIT_H2 := by
  intro B W _ M _ _ cs χ e N Y k K _ hK hN hY
  refine ⟨HXH2Aux.coclosed cs χ k K hK N hN, fun γ' _ => HXH2Aux.partA cs χ e k K hK γ', ?_⟩
  intro H hcase
  rcases hcase with ⟨hk, hcl, hHdef⟩ | ⟨hk, hcl, hHdef⟩
  · refine HXH2Aux.coreB cs χ e N Y k K hK hN hY (-1) (by norm_num) (by rw [neg_one_smul]; exact hcl) H
      (fun y => ?_) (fun y hy β hβ => HXH2Aux.h1a cs χ e k hk y ?_ β hβ)
    · rw [hHdef, Set.mem_setOf_eq]
      constructor <;> intro h <;> linarith
    · rw [hHdef] at hy; exact hy
  · refine HXH2Aux.coreB cs χ e N Y k K hK hN hY 1 (by norm_num) (by rw [one_smul]; exact hcl) H
      (fun y => ?_) (fun y hy β hβ => HXH2Aux.h1b cs χ e k hk y ?_ β hβ)
    · rw [hHdef, Set.mem_setOf_eq]
      constructor <;> intro h <;> linarith
    · rw [hHdef] at hy; exact hy
