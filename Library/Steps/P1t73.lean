/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.Brg
public import Library.Steps.Jshr
public import Library.Steps.Fspl
public import Library.Steps.P1listx
public import Library.Steps.P1o5
public import Library.Steps.O4r

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T73H

open F1 F16 FUSS P1OF

def SIGNALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      P1FCP.SIGN cs χ m ρ (fun _ => 1)

def LISTALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      P1FCP.LISTEX cs χ m ρ

end P1T73H

namespace P1T73H

open F2

/-- interval-shelling data of `K` (facets
`Fc i`, `m` vertices, restriction faces `τ i`, `i < N`) and of `L` (facets `Gc j`, `m'` vertices, restriction faces `ρ j`,
`j < N'`) give interval-shelling data of the join `K * L`: the facets `Fc i ⊔ Gc j` in the lexicographic order of `(i, j)`
(number `n = j + N' * i`), with `m + m'` vertices and restriction faces `τ i ⊔ ρ j`. -/
def JSH_A : Prop :=
  ∀ (V : Type) [LinearOrder V] (V' : Type) [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (m m' N N' : ℕ) (Fc τ : ℕ → Finset V) (Gc ρ : ℕ → Finset V'),
    LFR2A1.IvData K m N Fc τ → LFR2A1.IvData L m' N' Gc ρ →
      LFR2A1.IvData (join K L) (m + m') (N * N')
        (fun n => joinFace (Fc (n / N')) (Gc (n % N')))
        (fun n => joinFace (τ (n / N')) (ρ (n % N')))

/-- prescribed restriction faces carry over to the join. -/
def JSH_B : Prop :=
  ∀ (V : Type) [LinearOrder V] (V' : Type) [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (m m' N N' : ℕ) (Fc τ : ℕ → Finset V) (Gc ρ : ℕ → Finset V'),
    LFR2A1.IvData K m N Fc τ → LFR2A1.IvData L m' N' Gc ρ →
      ∀ (σ₁ : Finset V) (σ₂ : Finset V'), (∀ i < N, σ₁ ⊆ Fc i → σ₁ ⊆ τ i) → (∀ j < N', σ₂ ⊆ Gc j → σ₂ ⊆ ρ j) →
        ∀ n < N * N', joinFace σ₁ σ₂ ⊆ joinFace (Fc (n / N')) (Gc (n % N')) →
          joinFace σ₁ σ₂ ⊆ joinFace (τ (n / N')) (ρ (n % N'))

/-- the joint shelling of a join, both parts. -/
def UNIT_JSHR : Prop := JSH_A ∧ JSH_B

end P1T73H

namespace P1T73H

open F1 F16 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

noncomputable def padV {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p] (v : FussVtx {b // p b}) : FussVtx B :=
  ⟨HXBRGAux.emb p v.root, v.colour, HXBRGAux.emb p v.pt⟩

noncomputable def PhiF {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p] :
    FussVtx {b // p b} ⊕ₗ FussVtx {b // ¬ p b} → FussVtx B :=
  fun z => Sum.elim (padV p) (padV (fun b => ¬ p b)) (ofLex z)

/-- for a split `p`, `CPF^(m)(W)` is the
image under `PhiF p` of the join of the complexes of the two parts (restricted matrices and colourings, the same `m`). -/
def FSPLIT_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      cpfL cs χ m = (F2.join (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
        (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m)).image
          (Finset.image (PhiF p))

/-- `PhiF p` is injective on the vertices of the faces of the
join. -/
def FSPLIT_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      ∀ S ∈ F2.join (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m),
        ∀ S' ∈ F2.join (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m),
        ∀ x ∈ S, ∀ y ∈ S', PhiF p x = PhiF p y → x = y

/-- the identification of a split system with the join, both parts. -/
def UNIT_FSPL : Prop := FSPLIT_A ∧ FSPLIT_B

end P1T73H

namespace P1T73

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- for every finite Coxeter system (irreducible or not), colouring
`χ`, `m ≥ 1` and nonempty face `σ` of `CPF^(m)(W)`: there are interval-shelling data of `CPF^(m)(W)` (facets of `|B|`
vertices, restriction faces `τ i`) in which `σ` lies in the restriction face of every facet that contains it; and (7.5) the
costar of `σ` is a complex, has interval-shelling data with facets of `|B|` vertices, is shellable, and has the dimension of
`CPF^(m)(W)`. -/
def T73ALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ σ : Finset (FussVtx B), σ ∈ cpfL cs χ m → σ.Nonempty →
      (∃ (N : ℕ) (Fc τ : ℕ → Finset (FussVtx B)), LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N Fc τ ∧
        ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) ∧
      IsComplex (LFR2A1.costar (cpfL cs χ m) σ) ∧
      (∃ (N' : ℕ) (Fc' τ' : ℕ → Finset (FussVtx B)),
        LFR2A1.IvData (LFR2A1.costar (cpfL cs χ m) σ) (Fintype.card B) N' Fc' τ') ∧
      SHL.Shellable (LFR2A1.costar (cpfL cs χ m) σ) ∧
      dim (LFR2A1.costar (cpfL cs χ m) σ) = dim (cpfL cs χ m)

def UNIT_P1T73 : Prop :=
  P1FCP.THM52 → P1FCP.LEM43B → P1FCP.L44 → P1T73H.SIGNALL → P1T73H.LISTALL → P1T73H.UNIT_JSHR → P1T73H.UNIT_FSPL →
    T73ALL

end P1T73

namespace HXP1T73Aux

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

theorem exists_paper_order {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    ∃ ρ, IsLabOrd cs χ m ρ := by
  classical
  let L := labelsM cs m
  let n := Fintype.card ↥L
  let e := Fintype.equivFin ↥L
  let tag (a : (B →₀ ℝ) × ℕ) := if h : a ∈ L then (e ⟨a, h⟩).val else 0
  let ρ (a : (B →₀ ℝ) × ℕ) := pos χ m a * n + tag a
  have small (a) (ha : a ∈ L) : tag a < n := by
    simpa only [tag, dite_eq_left ha] using (e ⟨a, ha⟩).isLt
  have ordered (a) (ha : a ∈ L) (b) (hab : pos χ m a < pos χ m b) : ρ a < ρ b := calc
    ρ a < pos χ m a * n + n := Nat.add_lt_add_left (small a ha) _
    _ = (pos χ m a + 1) * n := (Nat.succ_mul _ _).symm
    _ ≤ pos χ m b * n := Nat.mul_le_mul_right n hab
    _ ≤ ρ b := Nat.le_add_right _ _
  refine ⟨ρ, ?_, fun a ha b _ hab => ordered a ha b hab⟩
  intro a ha b hb hab
  have hp : pos χ m a = pos χ m b := by
    rcases lt_trichotomy (pos χ m a) (pos χ m b) with h | h | h
    · exact ((ordered a ha b h).ne hab).elim
    · exact h
    · exact ((ordered b hb a h).ne hab.symm).elim
  change pos χ m a * n + tag a = pos χ m b * n + tag b at hab
  rw [hp] at hab
  have ht := Nat.add_left_cancel hab
  simp only [tag, dite_eq_left (show a ∈ L from ha), dite_eq_left (show b ∈ L from hb)] at ht
  exact congrArg Subtype.val (e.injective (Fin.ext ht))

/-- A vertex of a nonempty face has an almost positive root, hence there is a node. -/
theorem nodes_of_nonempty_face {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {σ : Finset (FussVtx B)}
    (hσK : σ ∈ cpfL cs χ m) (hne : σ.Nonempty) : Nonempty B := by
  classical
  unfold cpfL at hσK
  obtain ⟨⟨f, z⟩, hpair, rfl⟩ := P1FCP.mem_image_any.mp hσK
  have hf : f ∈ gammaP χ m := (Finset.mem_product.mp hpair).1
  change (pf χ f z).Nonempty at hne
  unfold pf at hne
  obtain ⟨a, ha⟩ := Finset.image_nonempty.mp hne
  have hlabel := (Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hf).1) ha
  have hroot := (Finset.mem_product.mp (P1FCP.mem_filter_any.mp hlabel).1).1
  rcases (F16.CpfApi.mem_aPos cs a.1).mp hroot with hpos | ⟨i, _⟩
  · obtain ⟨w, i, _⟩ := hpos.1
    exact ⟨i⟩
  · exact ⟨i⟩

/-- Transport the shelling intervals and a prescribed face by a map injective on the vertices
that occur in faces. The target complex consists of the images of precisely those faces. -/
theorem prescribed_image {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {K : Finset (Finset V)} {m N : ℕ} {Fc τ : ℕ → Finset V} {σ : Finset V}
    (φ : V → V') (hφ : ∀ S ∈ K, ∀ T ∈ K, ∀ x ∈ S, ∀ y ∈ T, φ x = φ y → x = y)
    (hiv : LFR2A1.IvData K m N Fc τ) (hσ : σ ∈ K)
    (hp : ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) :
    LFR2A1.IvData (K.image (Finset.image φ)) m N
        (fun i => (Fc i).image φ) (fun i => (τ i).image φ) ∧
      ∀ i < N, σ.image φ ⊆ (Fc i).image φ → σ.image φ ⊆ (τ i).image φ := by
  let R : Set V := {v | ∃ S ∈ K, v ∈ S}
  have within {S : Finset V} (hS : S ∈ K) : ∀ v ∈ S, v ∈ R :=
    fun _ hv => ⟨S, hS, hv⟩
  have inj : Set.InjOn φ R := by
    rintro x ⟨S, hS, hx⟩ y ⟨T, hT, hy⟩ e
    exact hφ S hS T hT x hx y hy e
  have facet (i : ℕ) (hi : i < N) : Fc i ∈ K :=
    (LFR2A1.mem_of_interval hiv hi (hiv.1 i hi).2.1 (fun _ hx => hx)).1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨hcard, hτF, hinterval⟩ := hiv.1 i hi
    have hF := within (facet i hi)
    have hinjF : Set.InjOn φ (Fc i) := fun _ hx _ hy => inj (hF _ hx) (hF _ hy)
    refine ⟨(Finset.card_image_of_injOn hinjF).trans hcard, Finset.image_subset_image hτF, ?_⟩
    intro S hSF
    constructor
    · rintro ⟨hS, hnew⟩
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      have hTF := (HXBRGAux.image_subset_iff_of_injOn inj (within hT) hF).mp hSF
      apply Finset.image_subset_image
      exact (hinterval T hTF).mp ⟨hT, fun j hj hTj => hnew j hj (Finset.image_subset_image hTj)⟩
    · intro hτS
      obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.mp hSF
      have hT (v) (hv : v ∈ T) : v ∈ R := hF v (hTF hv)
      have hτ (v) (hv : v ∈ τ i) : v ∈ R := hF v (hτF hv)
      have hτT := (HXBRGAux.image_subset_iff_of_injOn inj hτ hT).mp hτS
      obtain ⟨hTK, hnew⟩ := (hinterval T hTF).mpr hτT
      refine ⟨Finset.mem_image_of_mem (Finset.image φ) hTK, ?_⟩
      intro j hj hTj
      exact hnew j hj ((HXBRGAux.image_subset_iff_of_injOn inj hT (within (facet j (hj.trans hi)))).mp hTj)
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨i, hi, hTi⟩ := hiv.2 T hT
    exact ⟨i, hi, Finset.image_subset_image hTi⟩
  · intro i hi hσF
    have hsub := (HXBRGAux.image_subset_iff_of_injOn inj (within hσ) (within (facet i hi))).mp hσF
    exact Finset.image_subset_image (hp i hi hsub)

theorem prescribed_irreducible (h52 : P1FCP.THM52) (h43 : P1FCP.LEM43B) (h44 : P1FCP.L44)
    (hSign : P1T73H.SIGNALL) (hList : P1T73H.LISTALL)
    {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (σ : Finset (FussVtx B)) (hσK : σ ∈ cpfL cs χ m) :
    ∃ (N : ℕ) (Fc τ : ℕ → Finset (FussVtx B)), LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N Fc τ ∧
      ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i := by
  obtain ⟨ρ, hρ⟩ := exists_paper_order cs χ m
  obtain ⟨N, Cs, zs, hL⟩ := hList B W M cs hirr χ m hm ρ hρ
  by_cases hne : σ.Nonempty
  · obtain ⟨k, _, hk, _⟩ := (P1FCP.unitProof_FC1P h52 h43 h44 M cs hirr χ m hm ρ hρ
        (fun _ => 1) (hSign B W M cs hirr χ m hm ρ hρ) ⟨N, Cs, zs, hL⟩ σ hσK hne).2
    exact ⟨N, _, _, hk N Cs zs hL⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    subst σ
    exact ⟨N, _, _, P1FCP.ivData_paper h52 h43 M cs hirr χ m hm ρ hρ N Cs zs hL,
      fun _ _ _ => Finset.empty_subset _⟩

/-- Induction on a bound for the rank, prescribing any face, including the empty face. -/
theorem prescribed_of_rank (h52 : P1FCP.THM52) (h43 : P1FCP.LEM43B) (h44 : P1FCP.L44)
    (hSign : P1T73H.SIGNALL) (hList : P1T73H.LISTALL) (hJoin : P1T73H.UNIT_JSHR)
    (hSplit : P1T73H.UNIT_FSPL) (n : ℕ) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), Fintype.card B ≤ n → Nonempty B →
      ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ σ : Finset (FussVtx B), σ ∈ cpfL cs χ m →
        ∃ (N : ℕ) (Fc τ : ℕ → Finset (FussVtx B)), LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N Fc τ ∧
          ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i := by
  induction n with
  | zero =>
    intro B W _ _ M _ _ cs hc hB
    have := Fintype.card_pos_iff.mpr hB
    omega
  | succ n ih =>
    intro B W _ _ M _ _ cs hc hB χ m hm σ hσK
    classical
    by_cases hirr : IsIrreducible M
    · exact prescribed_irreducible h52 h43 h44 hSign hList cs hirr χ m hm σ hσK
    · obtain ⟨p, hp, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := HXBRGAux.exists_split M hB hirr
      have := HXBRGAux.finite_restr cs hp
      have := HXBRGAux.finite_restr cs hp.neg
      let M₁ := HXBRGAux.restr M p
      let M₂ := HXBRGAux.restr M (fun b => ¬ p b)
      let χ₁ := HXBRGAux.chiR cs hp χ
      let χ₂ := HXBRGAux.chiR cs hp.neg χ
      let K₁ := cpfL M₁.toCoxeterSystem χ₁ m
      let K₂ := cpfL M₂.toCoxeterSystem χ₂ m
      have lt₁ := Fintype.card_subtype_lt (p := p) (x := b₂) hb₂
      have lt₂ := Fintype.card_subtype_lt (p := fun b => ¬ p b) (x := b₁) (not_not_intro hb₁)
      have hcard : Fintype.card {b // p b} + Fintype.card {b // ¬ p b} = Fintype.card B := by
        rw [Fintype.card_subtype_compl p]
        omega
      have hK : cpfL cs χ m = (F2.join K₁ K₂).image (Finset.image (P1T73H.PhiF p)) :=
        hSplit.1 B W M cs p hp χ m hm
      rw [hK] at hσK ⊢
      obtain ⟨S, hS, rfl⟩ := P1FCP.mem_image_any.mp hσK
      obtain ⟨⟨s, t⟩, hst, e⟩ := P1FCP.mem_image_any.mp hS
      change F2.joinFace s t = S at e
      subst S
      obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
      obtain ⟨N₁, F₁, τ₁, hiv₁, hpres₁⟩ :=
        ih _ _ M₁ M₁.toCoxeterSystem (by omega) ⟨⟨b₁, hb₁⟩⟩ χ₁ m hm s hs
      obtain ⟨N₂, F₂, τ₂, hiv₂, hpres₂⟩ :=
        ih _ _ M₂ M₂.toCoxeterSystem (by omega) ⟨⟨b₂, hb₂⟩⟩ χ₂ m hm t ht
      have hiv := hJoin.1 _ _ K₁ K₂ _ _ N₁ N₂ F₁ τ₁ F₂ τ₂ hiv₁ hiv₂
      have hpres := hJoin.2 _ _ K₁ K₂ _ _ N₁ N₂ F₁ τ₁ F₂ τ₂ hiv₁ hiv₂ s t hpres₁ hpres₂
      rw [hcard] at hiv
      exact ⟨N₁ * N₂, _, _, prescribed_image (P1T73H.PhiF p) (hSplit.2 B W M cs p hp χ m hm)
        hiv hS hpres⟩

end HXP1T73Aux

theorem P1T73.unitProof_P1T73 : P1T73.UNIT_P1T73 := by
  intro h52 h43 h44 hSign hList hJoin hSplit B W _ _ M _ _ cs χ m hm σ hσK hne
  let _ := FUSS.FussVtx.linearOrder B
  obtain ⟨N, Fc, τ, hiv, hpres⟩ := HXP1T73Aux.prescribed_of_rank h52 h43 h44 hSign hList hJoin hSplit
    (Fintype.card B) B W M cs le_rfl (HXP1T73Aux.nodes_of_nonempty_face cs χ m hσK hne) χ m hm σ hσK
  obtain ⟨_, _, ⟨N', e, _, _, _, hcost⟩, hcx, hsh, hdim⟩ :=
    LFR2A1.A1_shelling_criterion _ _ N Fc τ σ (P1FCP.cpfL_isComplex cs χ m) hiv hσK hne hpres
  exact ⟨⟨N, Fc, τ, hiv, hpres⟩, hcx, ⟨N', _, _, hcost⟩, hsh, hdim⟩

theorem P1T73H.LISTALL_bridge : @P1T73H.LISTALL = @P1LISTX.LISTALL := rfl
theorem P1T73H.JSH_A_bridge : @P1T73H.JSH_A = @JSHR.JSH_A := rfl
theorem P1T73H.JSH_B_bridge : @P1T73H.JSH_B = @JSHR.JSH_B := rfl
theorem P1T73H.UNIT_JSHR_bridge : @P1T73H.UNIT_JSHR = @JSHR.UNIT_JSHR := rfl
theorem P1T73H.padV_bridge : @P1T73H.padV = @FSPL.padV := rfl
theorem P1T73H.PhiF_bridge : @P1T73H.PhiF = @FSPL.PhiF := rfl
theorem P1T73H.FSPLIT_A_bridge : @P1T73H.FSPLIT_A = @FSPL.FSPLIT_A := rfl
theorem P1T73H.FSPLIT_B_bridge : @P1T73H.FSPLIT_B = @FSPL.FSPLIT_B := rfl
theorem P1T73H.UNIT_FSPL_bridge : @P1T73H.UNIT_FSPL = @FSPL.UNIT_FSPL := rfl

theorem P1T73H.THM52_bridge : @P1FCP.THM52 = @P1F5.THM52 := rfl
theorem P1T73H.LEM43B_bridge : @P1FCP.LEM43B = @P1F5.LEM43B := rfl
theorem P1T73H.L44_bridge : @P1FCP.L44 = @P1F4R.L44 := rfl
