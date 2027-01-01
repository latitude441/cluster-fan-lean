/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5T42

open F16 Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a_ij = -2 cos(π / m_ij)` (`= 2` on the diagonal). -/
noncomputable def aij (M : CoxeterMatrix B) (i j : B) : ℝ := -2 * Real.cos (Real.pi / M i j)

/-- The piecewise-linear involution `τ` of Proposition 4.1. -/
noncomputable def tau [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if χ.colour i = false then x i
    else -x i - ∑ j ∈ (Finset.univ.filter fun j => χ.colour j = false), aij M i j * max (x j) 0

/-- `cone(T)`: the non-negative combinations of the vectors of `T`. -/
def coneT (T : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {x | ∃ c : (B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 ≤ c b) ∧ x = ∑ b ∈ T, c b • b}

/-- `σ` of the orbit of `b`: `b` if `F b = b`, else `b + F b`. -/
noncomputable def sig [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : B →₀ ℝ) : B →₀ ℝ :=
  if Sphi χ b = b then b else b + Sphi χ b

/-- (a): for `S T = T`, `cone(T) ∩ Fix(τ) = C_T`, simplicial, of dimension the number of orbits. -/
def T42A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ T ∈ gammaC χ, T.image (Sphi χ) = T →
      {x | x ∈ coneT T ∧ tau χ x = x} = coneT (T.image (sig χ)) ∧
      LinearIndependent ℝ (fun y : T.image (sig χ) => (y : B →₀ ℝ)) ∧
      Module.finrank ℝ (Submodule.span ℝ (↑(T.image (sig χ)) : Set (B →₀ ℝ))) =
        (T.image fun b => ({b, Sphi χ b} : Finset (B →₀ ℝ))).card

/-- (b): the cones `C_T`, `S T = T`, form a simplicial fan with support `Fix(τ)`, and `C_T ∩ C_T' = C_(T ∩ T')`. -/
def T42B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      {x | tau χ x = x} = ⋃ T ∈ (gammaC χ).filter (fun T => T.image (Sphi χ) = T), coneT (T.image (sig χ)) ∧
      (∀ T ∈ gammaC χ, T.image (Sphi χ) = T → ∀ U ⊆ T.image (sig χ),
        ∃ T' ∈ gammaC χ, T'.image (Sphi χ) = T' ∧ T' ⊆ T ∧ coneT U = coneT (T'.image (sig χ))) ∧
      (∀ T ∈ gammaC χ, ∀ T' ∈ gammaC χ, T.image (Sphi χ) = T → T'.image (Sphi χ) = T' →
        coneT (T.image (sig χ)) ∩ coneT (T'.image (sig χ)) = coneT ((T ∩ T').image (sig χ)))

/-- Theorem 4.2 (a), (b) of the enumeration paper. -/
def UNIT_P5T42 : Prop := T42A ∧ T42B

end P5T42

namespace HXP5T42Aux

open F16 P5T42 Classical
open HXRF.U22tAux (basis3Roots basis3Unique RootRelint3)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : F18.CoxFactor)

local notation "V" => (Q.B →₀ ℝ)
local notation "S" => Sphi Q.chi
local notation "σ" => sig Q.chi
local notation "orb" => (fun b : V => ({b, S b} : Finset V))

/-- The class-product formula uses zero edge weights within a colour class. -/
theorem tau_bridge (x : V) : tau Q.chi x = HXU06.U06oAux.tau Q true x := by
  classical
  ext i
  change (if Q.chi.colour i = false then x i else -x i -
    ∑ j ∈ Finset.univ.filter (fun j => Q.chi.colour j = false),
      aij Q.M i j * max (x j) 0) = _
  rw [HXU06.U06oAux.tau_apply]
  cases hi : Q.chi.colour i with
  | false => simp
  | true =>
    simp only [Bool.true_eq_false, ite_false, ite_true, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Q.chi.colour j = false
    · have hij : i ≠ j := fun h => by simp [← h, hi] at hj
      simp [hj, aij, HXU06.U06oAux.edgeWeight, F9.Plane.cosMatrix_apply, hij]
    · have he : Q.chi.colour j = true := by cases h : Q.chi.colour j <;> simp_all
      simp [hj, HXU06.U06oAux.edge_same Q (hi.trans he.symm)]

/-- Nonnegative label expansions intertwine the two actions. -/
theorem tau_expansion {T : Finset V} (hT : T ∈ gammaC Q.chi) (c : V → ℝ)
    (hc : ∀ b ∈ T, 0 ≤ c b) :
    tau Q.chi (∑ b ∈ T, c b • b) = ∑ b ∈ T, c b • S b := by
  classical
  obtain ⟨labels, compat⟩ := (F44.Bridge.mem_gammaC_iff Q.chi T).mp hT
  have fam : HXU06.U06oAux.RootFamily Q (fun b : T => (b : V)) :=
    ⟨fun b => labels b.property, Subtype.val_injective, fun a b h =>
      HXU06.U06oAux.sign_of_compat Q (labels a.property) (labels b.property)
        (compat a a.property b b.property (fun e => h (Subtype.ext e)))⟩
  rw [tau_bridge]
  ext i
  have eval (j : Q.B) :
      (∑ b ∈ T, c b • b) j = ∑ b : T, c b.val * b.val j := by
    rw [← T.sum_attach]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.univ_eq_attach]
  rw [HXU06.U06oAux.weighted_tau Q fam (fun b => c b.val) (fun b => hc b.val b.property)
    eval true i]
  rw [← T.sum_attach]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun b _ => by
    rw [HXU06.U06oAux.sphi_tau Q (labels b.property)]

theorem twice_on_face {T : Finset V} (hT : T ∈ gammaC Q.chi) {b : V} (hb : b ∈ T) :
    S (S b) = b :=
  F44.Bridge.sphi_sphi Q.cs Q.chi (((F44.Bridge.mem_gammaC_iff Q.chi T).mp hT).1 hb)

theorem permuted_expansion {T : Finset V} (hT : T ∈ gammaC Q.chi) (c : V → ℝ) :
    ∑ b ∈ T.image S, c (S b) • b = ∑ b ∈ T, c b • S b := by
  classical
  have inj : Set.InjOn S (↑T : Set V) := fun a ha b hb e =>
    (twice_on_face Q hT ha).symm.trans ((congrArg S e).trans (twice_on_face Q hT hb))
  rw [Finset.sum_image inj]
  exact Finset.sum_congr rfl fun b hb => by rw [twice_on_face Q hT hb]

theorem stable_mem {T : Finset V} (hs : T.image S = T) {b : V} (hb : b ∈ T) : S b ∈ T :=
  hs ▸ Finset.mem_image_of_mem S hb

theorem sig_sum (b : V) : σ b = ∑ a ∈ orb b, a := by
  classical
  by_cases h : S b = b <;> simp [sig, h, Ne.symm]

theorem sig_partner {T : Finset V} (hT : T ∈ gammaC Q.chi) {b : V} (hb : b ∈ T) :
    σ (S b) = σ b := by
  rw [sig_sum, sig_sum]
  change (∑ a ∈ ({S b, S (S b)} : Finset V), a) = ∑ a ∈ ({b, S b} : Finset V), a
  rw [twice_on_face Q hT hb, Finset.pair_comm]

theorem subset_sum_eq_iff {T A D : Finset V} (hT : T ∈ gammaC Q.chi)
    (hA : A ⊆ T) (hD : D ⊆ T) :
    (∑ b ∈ A, b) = (∑ b ∈ D, b) ↔ A = D := by
  classical
  refine ⟨fun e => ?_, fun h => h ▸ rfl⟩
  let w (U : Finset V) (b : V) : ℝ := if b ∈ U then 1 else 0
  have expand (U : Finset V) (hu : U ⊆ T) : ∑ b ∈ T, w U b • b = ∑ b ∈ U, b := by
    rw [← Finset.sum_subset hu (f := fun b => w U b • b) (fun b _ h => by simp [w, h])]
    exact Finset.sum_congr rfl fun b hb => by simp [w, hb]
  have hi : LinearIndepOn ℝ id (↑T : Set V) := basis3Roots Q.cs Q.chi T hT
  have he := linearIndepOn_finset_iffₛ.mp hi (w A) (w D)
    ((expand A hA).trans (e.trans (expand D hD).symm))
  ext b
  constructor
  · intro hb
    by_contra hn
    simpa [w, hb, hn] using he b (hA hb)
  · intro hb
    by_contra hn
    simpa [w, hb, hn] using he b (hD hb)

theorem orbit_subset {T : Finset V} (hs : T.image S = T) {b : V} (hb : b ∈ T) :
    orb b ⊆ T :=
  Finset.insert_subset hb (Finset.singleton_subset_iff.mpr (stable_mem Q hs hb))

theorem orbit_fiber {T : Finset V} (hT : T ∈ gammaC Q.chi) (hs : T.image S = T)
    {b : V} (hb : b ∈ T) : T.filter (fun a => σ a = σ b) = orb b := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨ha, eq⟩ := Finset.mem_filter.mp ha
    rw [sig_sum, sig_sum] at eq
    have e := (subset_sum_eq_iff Q hT (orbit_subset Q hs ha) (orbit_subset Q hs hb)).mp eq
    exact e ▸ Finset.mem_insert_self _ _
  · intro ha
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact Finset.mem_filter.mpr ⟨hb, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨stable_mem Q hs hb, sig_partner Q hT hb⟩

/-- Expand a weighted sum of orbit generators into the original label coordinates. -/
theorem expand_sig {T : Finset V} (hT : T ∈ gammaC Q.chi) (hs : T.image S = T)
    (d : V → ℝ) :
    ∑ y ∈ T.image σ, d y • y = ∑ b ∈ T, d (σ b) • b := by
  classical
  apply Finset.sum_image'
  intro b hb
  calc
    d (σ b) • σ b = ∑ a ∈ orb b, d (σ b) • a := by
      conv_lhs => arg 2; rw [sig_sum]
      rw [Finset.smul_sum]
    _ = ∑ a ∈ T.filter (fun a => σ a = σ b), d (σ a) • a := by
      rw [← orbit_fiber Q hT hs hb]
      exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

theorem fixed_cone {T : Finset V} (hT : T ∈ gammaC Q.chi) (hs : T.image S = T) :
    {x | x ∈ coneT T ∧ tau Q.chi x = x} = coneT (T.image σ) := by
  classical
  ext x
  change (x ∈ coneT T ∧ tau Q.chi x = x) ↔ x ∈ coneT (T.image σ)
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hfix⟩
    have hi : LinearIndepOn ℝ id (↑T : Set V) := basis3Roots Q.cs Q.chi T hT
    have e := permuted_expansion Q hT c
    rw [hs] at e
    have invariant := linearIndepOn_finset_iffₛ.mp hi (fun b => c (S b)) c
      (e.trans ((tau_expansion Q hT c hc).symm.trans hfix))
    let d (y : V) : ℝ := if h : ∃ a ∈ T, σ a = y then c h.choose else 0
    have value (b : V) (hb : b ∈ T) : d (σ b) = c b := by
      have h : ∃ a ∈ T, σ a = σ b := ⟨b, hb, rfl⟩
      have hm : h.choose ∈ T.filter (fun a => σ a = σ b) := Finset.mem_filter.mpr h.choose_spec
      rw [orbit_fiber Q hT hs hb] at hm
      rw [show d (σ b) = c h.choose from dite_eq_left h]
      rcases Finset.mem_insert.mp hm with he | he
      · rw [he]
      · rw [Finset.mem_singleton.mp he, invariant b hb]
    refine ⟨d, ?_, ?_⟩
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [value b hb]
      exact hc b hb
    · rw [expand_sig Q hT hs]
      exact Finset.sum_congr rfl fun b hb => by rw [value b hb]
  · rintro ⟨d, hd, hx⟩
    have e := hx.trans (expand_sig Q hT hs d)
    have hn (b : V) (hb : b ∈ T) : 0 ≤ d (σ b) := hd _ (Finset.mem_image_of_mem _ hb)
    refine ⟨⟨_, hn, e⟩, ?_⟩
    rw [e, tau_expansion Q hT _ hn, ← permuted_expansion Q hT (fun b => d (σ b)), hs]
    exact Finset.sum_congr rfl fun b hb => by rw [sig_partner Q hT hb]

theorem independent_sig {T : Finset V} (hT : T ∈ gammaC Q.chi) (hs : T.image S = T) :
    LinearIndependent ℝ (fun y : T.image σ => (y : V)) := by
  classical
  change LinearIndepOn ℝ id (↑(T.image σ) : Set V)
  apply linearIndepOn_finset_iffₛ.mpr
  intro f g eq y hy
  have hi : LinearIndepOn ℝ id (↑T : Set V) := basis3Roots Q.cs Q.chi T hT
  have e := (expand_sig Q hT hs f).symm.trans (eq.trans (expand_sig Q hT hs g))
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact linearIndepOn_finset_iffₛ.mp hi _ _ e b hb

theorem dimension_sig {T : Finset V} (hT : T ∈ gammaC Q.chi) (hs : T.image S = T) :
    Module.finrank ℝ (Submodule.span ℝ (↑(T.image σ) : Set V)) = (T.image orb).card := by
  classical
  rw [finrank_span_finset_eq_card (s := T.image σ) (independent_sig Q hT hs)]
  let g (A : Finset V) := ∑ b ∈ A, b
  have hm : (T.image orb).image g = T.image σ := by
    rw [Finset.image_image]
    exact Finset.image_congr fun b _ => (sig_sum Q b).symm
  rw [← hm]
  apply Finset.card_image_of_injOn
  intro A hA D hD eq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hD
  exact (subset_sum_eq_iff Q hT (orbit_subset Q hs ha) (orbit_subset Q hs hb)).mp eq

theorem closed_image {T : Finset V} (hT : T ∈ gammaC Q.chi) (h : ∀ b ∈ T, S b ∈ T) :
    T.image S = T := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact h b hb
  · intro ha
    exact Finset.mem_image.mpr ⟨S a, h a ha, twice_on_face Q hT ha⟩

theorem fixed_cover :
    {x | tau Q.chi x = x} =
      ⋃ T ∈ (gammaC Q.chi).filter (fun T => T.image S = T), coneT (T.image σ) := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
  constructor
  · intro hfix
    obtain ⟨T, ⟨hT, c, hc, he⟩, unique⟩ := HXRF.U22tAux.rootFanCarriers3 Q x
    have hST : T.image S ∈ gammaC Q.chi := by
      convert F44.JvS.sphi_gammaC Q.cs Q.irr Q.chi T hT using 1
      ext b
      simp only [Finset.mem_image]
    have hn (b : V) (hb : b ∈ T) := (hc b hb).le
    have hs : T.image S = T := by
      apply unique
      refine ⟨hST, fun b => c (S b), ?_, ?_⟩
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        change 0 < c (S (S b))
        rw [twice_on_face Q hT hb]
        exact hc b hb
      · rw [permuted_expansion Q hT, ← tau_expansion Q hT c hn, he, hfix]
    refine ⟨T, ⟨hT, hs⟩, ?_⟩
    rw [← fixed_cone Q hT hs]
    exact ⟨⟨c, hn, he.symm⟩, hfix⟩
  · rintro ⟨T, ⟨hT, hs⟩, hx⟩
    rw [← fixed_cone Q hT hs] at hx
    exact hx.2

theorem generator_face {T : Finset V} (hT : T ∈ gammaC Q.chi) (hs : T.image S = T)
    (U : Finset V) (hu : U ⊆ T.image σ) :
    ∃ D ∈ gammaC Q.chi, D.image S = D ∧ D ⊆ T ∧ coneT U = coneT (D.image σ) := by
  classical
  let D := T.filter (fun b => σ b ∈ U)
  have sub : D ⊆ T := Finset.filter_subset _ _
  have hD := (gammaC_isComplex Q.cs Q.chi).2 T hT D sub
  refine ⟨D, hD, closed_image Q hD ?_, sub, ?_⟩
  · intro b hb
    have ⟨h₁, h₂⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨stable_mem Q hs h₁, (sig_partner Q hT h₁).symm ▸ h₂⟩
  · apply congrArg coneT
    ext y
    constructor
    · intro hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hu hy)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hy⟩, rfl⟩
    · intro hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hb).2

theorem cone_mono {D T : Finset V} (h : D ⊆ T) : coneT D ⊆ coneT T := by
  classical
  rintro x ⟨c, hc, rfl⟩
  let d (b : V) : ℝ := if b ∈ D then c b else 0
  refine ⟨d, fun b _ => ?_, ?_⟩
  · by_cases hb : b ∈ D <;> simp [d, hb, hc]
  · rw [← Finset.sum_subset h (f := fun b => d b • b) (fun b _ hb => by simp [d, hb])]
    exact Finset.sum_congr rfl fun b hb => by simp [d, hb]

theorem carrier_subset {C T : Finset V} (hC : C ∈ gammaC Q.chi) (hT : T ∈ gammaC Q.chi)
    {x : V} (hr : RootRelint3 C x) (hx : x ∈ coneT T) : C ⊆ T := by
  classical
  obtain ⟨c, hc, he⟩ := hx
  let D := T.filter (fun b => 0 < c b)
  have sub : D ⊆ T := Finset.filter_subset _ _
  have pos (b : V) (hb : b ∈ D) : 0 < c b := (Finset.mem_filter.mp hb).2
  have sumD : ∑ b ∈ D, c b • b = x := by
    rw [he]
    apply Finset.sum_subset sub
    intro b hb hn
    have hz : c b = 0 := le_antisymm (le_of_not_gt (fun hp => hn (Finset.mem_filter.mpr ⟨hb, hp⟩))) (hc b hb)
    rw [hz, zero_smul]
  obtain ⟨t, ht, eq⟩ := hr
  have hD := (gammaC_isComplex Q.cs Q.chi).2 T hT D sub
  exact (basis3Unique Q.cs Q.chi hC hD t c ht pos eq sumD).symm ▸ sub

theorem intersect_sig {T D : Finset V} (hT : T ∈ gammaC Q.chi) (hD : D ∈ gammaC Q.chi)
    (hs : T.image S = T) (hd : D.image S = D) :
    coneT (T.image σ) ∩ coneT (D.image σ) = coneT ((T ∩ D).image σ) := by
  classical
  have hI := (gammaC_isComplex Q.cs Q.chi).2 T hT (T ∩ D) Finset.inter_subset_left
  have hsI := closed_image Q hI (fun b hb =>
    Finset.mem_inter.mpr ⟨stable_mem Q hs (Finset.mem_inter.mp hb).1,
      stable_mem Q hd (Finset.mem_inter.mp hb).2⟩)
  rw [← fixed_cone Q hT hs, ← fixed_cone Q hD hd, ← fixed_cone Q hI hsI]
  ext x
  constructor
  · rintro ⟨⟨hxT, hf⟩, ⟨hxD, _⟩⟩
    obtain ⟨C, ⟨hC, hr⟩, _⟩ := HXRF.U22tAux.rootFanCarriers3 Q x
    have sub := Finset.subset_inter (carrier_subset Q hC hT hr hxT) (carrier_subset Q hC hD hr hxD)
    obtain ⟨c, hc, he⟩ := hr
    exact ⟨cone_mono Q sub ⟨c, fun b hb => (hc b hb).le, he.symm⟩, hf⟩
  · rintro ⟨hx, hf⟩
    exact ⟨⟨cone_mono Q Finset.inter_subset_left hx, hf⟩,
      ⟨cone_mono Q Finset.inter_subset_right hx, hf⟩⟩

end HXP5T42Aux

theorem P5T42.unitProof_P5T42 : P5T42.UNIT_P5T42 := by
  constructor
  · intro B W _ _ M _ _ cs hirr χ T hT hs
    let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
    exact ⟨HXP5T42Aux.fixed_cone Q hT hs, HXP5T42Aux.independent_sig Q hT hs,
      HXP5T42Aux.dimension_sig Q hT hs⟩
  · intro B W _ _ M _ _ cs hirr χ
    let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
    exact ⟨HXP5T42Aux.fixed_cover Q, fun _ hT hs => HXP5T42Aux.generator_face Q hT hs,
      fun _ hT _ hD hs hd => HXP5T42Aux.intersect_sig Q hT hD hs hd⟩
