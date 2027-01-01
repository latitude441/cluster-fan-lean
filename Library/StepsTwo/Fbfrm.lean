/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend
public import Library.StepsTwo.R2a1
public import Library.StepsTwo.K8p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFFBCOST

open F1 F16 F18 HXT486 HXRF SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Flattening: a lexicographically indexed list with the interval property (in the lexicographic order) and covering is,
renumbered by `ℕ` in increasing lexicographic order, explicit interval-shelling data. -/
theorem flatten {V : Type*} [LinearOrder V] (K : Finset (Finset V)) (m r : ℕ) (Nf : ℕ → ℕ)
    (Fp τp : ℕ → ℕ → Finset V) (hr : ∀ i, r ≤ i → Nf i = 0)
    (hlist : ∀ i k, k < Nf i → (Fp i k).card = m ∧ τp i k ⊆ Fp i k ∧
      ∀ S, S ⊆ Fp i k → ((S ∈ K ∧ ∀ i' k', k' < Nf i' → LFCSK8P.LexLt i' k' i k → ¬ S ⊆ Fp i' k') ↔ τp i k ⊆ S))
    (hcov : ∀ S ∈ K, ∃ i k, k < Nf i ∧ S ⊆ Fp i k) :
    ∃ (N : ℕ) (e : ℕ → ℕ × ℕ), (∀ n < N, (e n).2 < Nf (e n).1) ∧
      LFCSK8P.IvD K m N (fun n => Fp (e n).1 (e n).2) (fun n => τp (e n).1 (e n).2) := by
  classical
  let P : Finset (Lex (ℕ × ℕ)) :=
    (Finset.range r).biUnion (fun i => (Finset.range (Nf i)).image (fun k => toLex (i, k)))
  have memP : ∀ x : ℕ × ℕ, toLex x ∈ P ↔ x.2 < Nf x.1 := by
    intro x
    constructor
    · intro h
      obtain ⟨i, _, hk⟩ := Finset.mem_biUnion.mp h
      obtain ⟨k, hk', he⟩ := Finset.mem_image.mp hk
      have hx : (i, k) = x := toLex.injective he
      subst hx
      exact Finset.mem_range.mp hk'
    · intro h
      refine Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ⟨x.2, Finset.mem_range.mpr h, rfl⟩⟩
      by_contra hc
      rw [hr x.1 (not_lt.mp hc)] at h
      omega
  let emb := P.orderEmbOfFin rfl
  let e : ℕ → ℕ × ℕ := fun n => if h : n < P.card then ofLex (emb ⟨n, h⟩) else (0, 0)
  have hemb : ∀ n (h : n < P.card), toLex (e n) = emb ⟨n, h⟩ := by
    intro n h
    show toLex (if h' : n < P.card then ofLex (emb ⟨n, h'⟩) else (0, 0)) = emb ⟨n, h⟩
    rw [dif_pos h]
    rfl
  have hin : ∀ n < P.card, (e n).2 < Nf (e n).1 := by
    intro n h
    rw [← memP, hemb n h]
    exact Finset.orderEmbOfFin_mem P rfl ⟨n, h⟩
  have hlt : ∀ n' n, n' < n → n < P.card → LFCSK8P.LexLt (e n').1 (e n').2 (e n).1 (e n).2 := by
    intro n' n h hn
    have h' : n' < P.card := lt_trans h hn
    have := emb.strictMono (show (⟨n', h'⟩ : Fin P.card) < ⟨n, hn⟩ from h)
    rw [← hemb n' h', ← hemb n hn] at this
    exact Prod.Lex.toLex_lt_toLex.mp this
  have hfind : ∀ i k, k < Nf i → ∃ n, ∃ h : n < P.card, e n = (i, k) := by
    intro i k hk
    have hm : toLex (i, k) ∈ (P : Set (Lex (ℕ × ℕ))) := (memP (i, k)).2 hk
    rw [← Finset.range_orderEmbOfFin P rfl] at hm
    obtain ⟨j, hj⟩ := hm
    refine ⟨j.val, j.isLt, toLex.injective ?_⟩
    rw [hemb j.val j.isLt]
    exact hj
  have hbefore : ∀ n (hn : n < P.card) i' k', k' < Nf i' → LFCSK8P.LexLt i' k' (e n).1 (e n).2 →
      ∃ n' < n, e n' = (i', k') := by
    intro n hn i' k' hk' hlex
    obtain ⟨n', hn', he'⟩ := hfind i' k' hk'
    refine ⟨n', ?_, he'⟩
    have hl : toLex (i', k') < toLex (e n) := Prod.Lex.toLex_lt_toLex.mpr hlex
    rw [← he', hemb n' hn', hemb n hn] at hl
    exact emb.lt_iff_lt.mp hl
  refine ⟨P.card, e, hin, ?_⟩
  unfold LFCSK8P.IvD
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨hcard, hsub, hiff⟩ := hlist (e n).1 (e n).2 (hin n hn)
    refine ⟨hcard, hsub, fun S hS => Iff.trans ?_ (hiff S hS)⟩
    constructor
    · rintro ⟨hK, hno⟩
      refine ⟨hK, fun i' k' hk' hlex hsub' => ?_⟩
      obtain ⟨n', hn', he'⟩ := hbefore n hn i' k' hk' hlex
      apply hno n' hn'
      show S ⊆ Fp (e n').1 (e n').2
      rw [he']
      exact hsub'
    · rintro ⟨hK, hno⟩
      refine ⟨hK, fun j hj hsub' => ?_⟩
      exact hno (e j).1 (e j).2 (hin j (lt_trans hj hn)) (hlt j n hj hn) hsub'
  · intro S hS
    obtain ⟨i, k, hk, hsub⟩ := hcov S hS
    obtain ⟨n, hn, he⟩ := hfind i k hk
    refine ⟨n, hn, ?_⟩
    show S ⊆ Fp (e n).1 (e n).2
    rw [he]
    exact hsub

/-- The costar of `σ` in `K`: -/
def costar {V : Type*} [DecidableEq V] (K : Finset (Finset V)) (σ : Finset V) : Finset (Finset V) :=
  K.filter (fun S => ¬ σ ⊆ S)

/-- Bridge to the installed abstract criterion: -/
theorem costar_bridge {V : Type*} [LinearOrder V] (K : Finset (Finset V)) (σ : Finset V) :
    costar K σ = LFR2A1.costar K σ := by
  ext S
  simp [costar, LFR2A1.costar]

/-- a complex with interval-shelling data in which every facet containing the nonempty face `σ` has
`σ` in its restriction face has a costar of `σ` that is a complex, shellable, of the same dimension. -/
def A1STMT : Prop :=
  ∀ (V : Type) [LinearOrder V] (K : Finset (Finset V)) (m N : ℕ) (Fc τ : ℕ → Finset V) (σ : Finset V),
    IsComplex K → LFCSK8P.IvD K m N Fc τ → σ ∈ K → σ.Nonempty → (∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) →
      IsComplex (costar K σ) ∧ Shellable (costar K σ) ∧ dim (costar K σ) = dim K

/-- outside text Lemma 12.1 and Corollary 12.2, with the product Lemma 14.7 of
the main paper: for every block `b` of the member, the free new part `M_b \ M'_b` (the faces `t` without N-atoms for which
`t ∪ A_b` is new) has explicit interval-shelling data whose facets have `m - |A_b|` atoms, in which every listed facet `G_k` with `σ₀ ⊆ G_k ∪ A_b` has
the free part `σ₀ \ A_b` of `σ₀` in its restriction face. -/
def FREE (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (m : ℕ)
    (σ₀ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ b, ∃ (N mf : ℕ) (G σ : ℕ → Finset (AtomOf (CPFVtx Q.B))),
    LFCSK8P.IvD (Mblk Q F u 1 L b \ Mpblk Q F u 1 L tb b) mf N G σ ∧ mf + (Ablk Q F u 1 L b).card = m ∧
      ∀ k < N, σ₀ ⊆ G k ∪ Ablk Q F u 1 L b → σ₀ \ Ablk Q F u 1 L b ⊆ σ k

/-- outside text Lemma 13.1, (13.2): at every
block `b` and block minimum `z`, every new face of the block that contains `σ₀` has the N-atoms of `σ₀` in `R = Rblk b z`. -/
def NEUT (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ)
    (σ₀ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ b z, IsBlockMin Q L b z → ∀ S ∈ Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b, σ₀ ⊆ S →
    σ₀ ∩ Ablk Q F u 1 L b ⊆ Rblk Q F u 1 L b z

theorem COSTAR (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (hnf : IsNF Q L u 1)
    (tb : Q.G → ℕ) (ht : IsBlockOrder Q L tb) (m : ℕ) (σ₀ : Finset (AtomOf (CPFVtx Q.B)))
    (hσK : σ₀ ∈ piece Q (some F) u 1) (hσ : σ₀.Nonempty)
    (hfree : FREE Q F u L tb m σ₀) (hneut : NEUT Q F u L tb σ₀) (hA1 : A1STMT) :
    (∃ (N : ℕ) (Fc τ : ℕ → Finset (AtomOf (CPFVtx Q.B))), LFCSK8P.IvD (piece Q (some F) u 1) m N Fc τ ∧
        ∀ n < N, σ₀ ⊆ Fc n → σ₀ ⊆ τ n) ∧
      IsComplex (costar (piece Q (some F) u 1) σ₀) ∧ Shellable (costar (piece Q (some F) u 1) σ₀) ∧
        dim (costar (piece Q (some F) u 1) σ₀) = dim (piece Q (some F) u 1) := by
  classical
  -- representatives of the block values and block minima
  let rep : ℕ → Q.G := fun i => if h : ∃ b, tb b = i then h.choose else 1
  have hrep : ∀ b, tb (rep (tb b)) = tb b := by
    intro b
    have h : ∃ b', tb b' = tb b := ⟨b, rfl⟩
    show tb (if h' : ∃ b', tb b' = tb b then h'.choose else 1) = tb b
    rw [dif_pos h]
    exact h.choose_spec
  let zm : ℕ → Q.G := fun i => (U03Aux.blockMin_exists Q L (rep i)).choose
  have hzm : ∀ i, IsBlockMin Q L (rep i) (zm i) := fun i => (U03Aux.blockMin_exists Q L (rep i)).choose_spec
  unfold FREE at hfree
  choose N' mf' G' σ' hD hm hσf using hfree
  let Nf : ℕ → ℕ := fun i => if ∃ b, tb b = i then N' (rep i) else 0
  have hgap : ∀ i, (∀ b, tb b ≠ i) → Nf i = 0 := by
    intro i h
    show (if ∃ b, tb b = i then N' (rep i) else 0) = 0
    rw [if_neg (fun ⟨b, hb⟩ => h b hb)]
  have hNf : ∀ i k, k < Nf i → k < N' (rep i) := by
    intro i k hk
    by_cases h : ∃ b, tb b = i
    · have : Nf i = N' (rep i) := if_pos h
      omega
    · have : Nf i = 0 := if_neg h
      omega
  have hblk : ∀ b, LFCSK8P.IvD (Mblk Q F u 1 L (rep (tb b)) \ Mpblk Q F u 1 L tb (rep (tb b)))
      (mf' (rep (tb b))) (Nf (tb b)) (G' (rep (tb b))) (σ' (rep (tb b))) := by
    intro b
    have : Nf (tb b) = N' (rep (tb b)) := if_pos ⟨b, rfl⟩
    rw [this]
    exact hD _
  obtain ⟨h1, h2⟩ := LFCSK8P.K8P Q F u L hnf tb ht rep hrep zm hzm Nf (fun i => mf' (rep i)) (fun i => G' (rep i))
    (fun i => σ' (rep i)) hgap hblk
  -- a bound for the block values
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let r := Finset.univ.sup tb + 1
  have hr : ∀ i, r ≤ i → Nf i = 0 := by
    intro i hi
    apply hgap
    intro b hb
    have : tb b ≤ Finset.univ.sup tb := Finset.le_sup (Finset.mem_univ b)
    omega
  have hlist : ∀ i k, k < Nf i → (G' (rep i) k ∪ Ablk Q F u 1 L (rep i)).card = m ∧
      σ' (rep i) k ∪ Rblk Q F u 1 L (rep i) (zm i) ⊆ G' (rep i) k ∪ Ablk Q F u 1 L (rep i) ∧
      ∀ S, S ⊆ G' (rep i) k ∪ Ablk Q F u 1 L (rep i) →
        ((S ∈ piece Q (some F) u 1 ∧ ∀ i' k', k' < Nf i' → LFCSK8P.LexLt i' k' i k →
            ¬ S ⊆ G' (rep i') k' ∪ Ablk Q F u 1 L (rep i')) ↔
          σ' (rep i) k ∪ Rblk Q F u 1 L (rep i) (zm i) ⊆ S) := by
    intro i k hk
    obtain ⟨ha, hb, hc⟩ := h1 i k hk
    exact ⟨hb.trans (hm (rep i)), ha, hc⟩
  obtain ⟨N, e, hin, hiv⟩ := flatten (piece Q (some F) u 1) m r Nf (fun i k => G' (rep i) k ∪ Ablk Q F u 1 L (rep i))
    (fun i k => σ' (rep i) k ∪ Rblk Q F u 1 L (rep i) (zm i)) hr hlist h2
  -- form 2: every listed facet containing σ₀ has σ₀ in its restriction face
  have hform : ∀ n < N, σ₀ ⊆ G' (rep (e n).1) (e n).2 ∪ Ablk Q F u 1 L (rep (e n).1) →
      σ₀ ⊆ σ' (rep (e n).1) (e n).2 ∪ Rblk Q F u 1 L (rep (e n).1) (zm (e n).1) := by
    intro n hn hsub
    set i := (e n).1
    set k := (e n).2
    have hk : k < N' (rep i) := hNf i k (hin n hn)
    set A := Ablk Q F u 1 L (rep i) with hA
    obtain ⟨hRA, _, hiff⟩ := NCON.unitProof_NCON Q F u L hnf tb ht (rep i) (zm i) (hzm i)
    obtain ⟨_, hGsub, hint⟩ := (hD (rep i)).1 k hk
    have hGM := ((hint (G' (rep i) k) (Finset.Subset.refl _)).2 hGsub).1
    have hFnew : G' (rep i) k ∪ A ∈ Ublk Q F u 1 L (rep i) \ Oblk Q F u 1 L tb (rep i) :=
      (hiff _).2 ⟨G' (rep i) k, hGM, A, hRA, Finset.Subset.refl _, rfl⟩
    have h1' := hσf (rep i) k hk hsub
    have h2' := hneut (rep i) (zm i) (hzm i) _ hFnew hsub
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_right _ (h2' (Finset.mem_inter.mpr ⟨hx, hxA⟩))
    · exact Finset.mem_union_left _ (h1' (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
  have hK := U03Aux.piece_complex Q F u 1
  refine ⟨⟨N, _, _, hiv, fun n hn hsub => hform n hn hsub⟩, ?_⟩
  exact hA1 _ (piece Q (some F) u 1) m N _ _ σ₀ hK hiv hσK hσ (fun n hn hsub => hform n hn hsub)

/-! ## The transport to `K(F, w)` along the conjugation isomorphism -/

def FRAMESTMT (Q : CoxFactor) (F : F16.Refl) : Prop :=
  ∀ (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))), σ ∈ piece Q (some F) w 1 → σ.Nonempty →
    ∃ (g : Q.G) (L : Finset Q.B), IsNF Q L (g * w * g⁻¹) 1 ∧
      ∀ tb, IsBlockOrder Q L tb → NEUT Q F (g * w * g⁻¹) L tb (U04Aux.moveFace Q g σ)

def FREEAT (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) : Prop :=
  ∀ (g : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ), IsNF Q L (g * w * g⁻¹) 1 → IsBlockOrder Q L tb →
    ∃ m, FREE Q F (g * w * g⁻¹) L tb m (U04Aux.moveFace Q g σ)

theorem sub_map_symm_iff {V : Type*} (e : V ≃ V) (A B : Finset V) :
    A ⊆ B.map e.symm.toEmbedding ↔ A.map e.toEmbedding ⊆ B := by
  constructor
  · intro hAB x hx
    rw [Finset.mem_map_equiv] at hx
    have h2 := hAB hx
    rw [Finset.mem_map_equiv] at h2
    simpa using h2
  · intro hAB x hx
    have h1 : e x ∈ A.map e.toEmbedding := by
      rw [Finset.mem_map_equiv]; simpa using hx
    have h2 := hAB h1
    rw [Finset.mem_map_equiv]
    simpa using h2

theorem map_symm_sub_iff {V : Type*} (e : V ≃ V) (A B : Finset V) :
    B.map e.symm.toEmbedding ⊆ A ↔ B ⊆ A.map e.toEmbedding := by
  constructor
  · intro hBA x hx
    rw [Finset.mem_map_equiv]
    apply hBA
    rw [Finset.mem_map_equiv]
    simpa using hx
  · intro hBA x hx
    rw [Finset.mem_map_equiv] at hx
    have h2 := hBA (by simpa using hx)
    rw [Finset.mem_map_equiv] at h2
    simpa using h2

/-- Interval-shelling data transport along a bijection of the vertices. -/
theorem ivd_transport {V : Type*} [LinearOrder V] (e : V ≃ V) (K K' : Finset (Finset V))
    (hK : ∀ S, S ∈ K ↔ S.map e.toEmbedding ∈ K') {m N : ℕ} {Fc τ : ℕ → Finset V}
    (h : LFCSK8P.IvD K' m N Fc τ) :
    LFCSK8P.IvD K m N (fun n => (Fc n).map e.symm.toEmbedding) (fun n => (τ n).map e.symm.toEmbedding) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, fun S hS => ?_⟩
  · obtain ⟨hc, hsub, hint⟩ := h1 i hi
    refine ⟨by rw [Finset.card_map]; exact hc, Finset.map_subset_map.mpr hsub, fun S hS => ?_⟩
    have hS' := (sub_map_symm_iff e S (Fc i)).1 hS
    rw [hK S, map_symm_sub_iff e S (τ i), ← hint _ hS']
    simp only [sub_map_symm_iff]
  · obtain ⟨i, hi, hsub⟩ := h2 _ ((hK S).1 hS)
    exact ⟨i, hi, (sub_map_symm_iff e S (Fc i)).2 hsub⟩

theorem act_inv_act (Q : CoxFactor) (g : Q.G) (x : CPFVtx Q.B) : act Q.cs g⁻¹ (act Q.cs g x) = x := by
  rw [← U04Aux.Extreme.HalfTurn.act_mul_v, inv_mul_cancel, U04Aux.Extreme.HalfTurn.act_one_v]

/-- The conjugation isomorphism on atoms: `A ↦ g A` (the atom map of `moveFace`). -/
noncomputable def atomEquiv (Q : CoxFactor) (g : Q.G) : AtomOf (CPFVtx Q.B) ≃ AtomOf (CPFVtx Q.B) where
  toFun := F43.Shared.amap (act Q.cs g)
  invFun := F43.Shared.amap (act Q.cs g⁻¹)
  left_inv := by
    intro a
    cases a with
    | mk v =>
      apply congrArg AtomOf.mk
      change (v.image (act Q.cs g)).image (act Q.cs g⁻¹) = v
      simp [Finset.image_image, Function.comp_def, act_inv_act]
  right_inv := by
    intro a
    cases a with
    | mk v =>
      apply congrArg AtomOf.mk
      change (v.image (act Q.cs g⁻¹)).image (act Q.cs g) = v
      have h : ∀ x : CPFVtx Q.B, act Q.cs g (act Q.cs g⁻¹ x) = x := by
        intro x; simpa using act_inv_act Q g⁻¹ x
      simp [Finset.image_image, Function.comp_def, h]

theorem moveFace_eq_map (Q : CoxFactor) (g : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    U04Aux.moveFace Q g s = s.map (atomEquiv Q g).toEmbedding := by
  classical
  unfold U04Aux.moveFace
  rw [Finset.map_eq_image]
  rfl

theorem COSTAR2 (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσK : σ ∈ piece Q (some F) w 1) (hσ : σ.Nonempty)
    (hframe : FRAMESTMT Q F) (hfree : FREEAT Q F w σ) (hA1 : A1STMT) :
    (∃ (m N : ℕ) (Fc τ : ℕ → Finset (AtomOf (CPFVtx Q.B))), LFCSK8P.IvD (piece Q (some F) w 1) m N Fc τ ∧
        ∀ n < N, σ ⊆ Fc n → σ ⊆ τ n) ∧
      IsComplex (costar (piece Q (some F) w 1) σ) ∧ Shellable (costar (piece Q (some F) w 1) σ) ∧
        dim (costar (piece Q (some F) w 1) σ) = dim (piece Q (some F) w 1) := by
  classical
  obtain ⟨g, L, hnf, hneut⟩ := hframe w σ hσK hσ
  obtain ⟨tb, htb⟩ := U03Aux.blockOrder_exists Q L
  obtain ⟨m, hfr⟩ := hfree g L tb hnf htb
  have hK : ∀ S, S ∈ piece Q (some F) w 1 ↔ S.map (atomEquiv Q g).toEmbedding ∈ piece Q (some F) (g * w * g⁻¹) 1 := by
    intro S
    rw [← moveFace_eq_map]
    exact (U04Aux.moveFace_piece Q F w g S).symm
  have hσ' : σ.map (atomEquiv Q g).toEmbedding ∈ piece Q (some F) (g * w * g⁻¹) 1 := (hK σ).1 hσK
  have hne' : (σ.map (atomEquiv Q g).toEmbedding).Nonempty := hσ.map
  have hmv := moveFace_eq_map Q g σ
  rw [hmv] at hfr hneut
  obtain ⟨⟨N, Fc, τ, hiv, hform⟩, -⟩ :=
    COSTAR Q F (g * w * g⁻¹) L hnf tb htb m _ hσ' hne' hfr (hneut tb htb) hA1
  have hiv' := ivd_transport (atomEquiv Q g) _ _ hK hiv
  have hform' : ∀ n < N, σ ⊆ (fun n => (Fc n).map (atomEquiv Q g).symm.toEmbedding) n →
      σ ⊆ (fun n => (τ n).map (atomEquiv Q g).symm.toEmbedding) n := by
    intro n hn hsub
    exact (sub_map_symm_iff _ σ (τ n)).2 (hform n hn ((sub_map_symm_iff _ σ (Fc n)).1 hsub))
  refine ⟨⟨m, N, _, _, hiv', hform'⟩, ?_⟩
  exact hA1 _ (piece Q (some F) w 1) m N _ _ σ (U03Aux.piece_complex Q F w 1) hiv' hσK hσ hform'

theorem COSTAR2_Kfw (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσK : σ ∈ Kfw Q.cs Q.chi F w) (hσ : σ.Nonempty)
    (hframe : FRAMESTMT Q F) (hfree : FREEAT Q F w σ) (hA1 : A1STMT) :
    (∃ (m N : ℕ) (Fc τ : ℕ → Finset (AtomOf (CPFVtx Q.B))), LFCSK8P.IvD (Kfw Q.cs Q.chi F w) m N Fc τ ∧
        ∀ n < N, σ ⊆ Fc n → σ ⊆ τ n) ∧
      IsComplex (costar (Kfw Q.cs Q.chi F w) σ) ∧ Shellable (costar (Kfw Q.cs Q.chi F w) σ) ∧
        dim (costar (Kfw Q.cs Q.chi F w) σ) = dim (Kfw Q.cs Q.chi F w) := by
  rw [← L65CT.piece_eq_Kfw] at hσK ⊢
  exact COSTAR2 Q F w σ hσK hσ hframe hfree hA1

/-- The abstract criterion holds: -/
theorem A1STMT_holds : A1STMT := by
  intro V _ K m N Fc τ σ hK hiv hσK hσ h
  exact (LFR2A1.A1_shelling_criterion K m N Fc τ σ hK hiv hσK hσ h).2.2.2

theorem COSTAR2U (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσK : σ ∈ Kfw Q.cs Q.chi F w) (hσ : σ.Nonempty)
    (hframe : FRAMESTMT Q F) (hfree : FREEAT Q F w σ) :
    (∃ (m N : ℕ) (Fc τ : ℕ → Finset (AtomOf (CPFVtx Q.B))), LFCSK8P.IvD (Kfw Q.cs Q.chi F w) m N Fc τ ∧
        ∀ n < N, σ ⊆ Fc n → σ ⊆ τ n) ∧
      IsComplex (costar (Kfw Q.cs Q.chi F w) σ) ∧ Shellable (costar (Kfw Q.cs Q.chi F w) σ) ∧
        dim (costar (Kfw Q.cs Q.chi F w) σ) = dim (Kfw Q.cs Q.chi F w) :=
  COSTAR2_Kfw Q F w σ hσK hσ hframe hfree A1STMT_holds

def sgnF : F16.Refl → ℝ
  | F16.Refl.S => -1
  | F16.Refl.SR => 1

open Classical in

noncomputable def p0 (Q : CoxFactor) (F : F16.Refl) (σ : Finset (AtomOf (CPFVtx Q.B))) : Q.B →₀ ℝ :=
  ∑ A ∈ σ.filter (IsNAtom Q F), ∑ x ∈ A.val, x.pt

def EXISTDOM (Q : CoxFactor) (F : F16.Refl) : Prop :=
  ∀ (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))), σ ∈ piece Q (some F) w 1 →
    ∃ (g : Q.G) (L : Finset Q.B), IsNF Q L (g * w * g⁻¹) 1 ∧
      sgnF F • p0 Q F (U04Aux.moveFace Q g σ) ∈ F8.closedChamber Q.M

/-- The map of a member acts as `w` on the point of an N-vertex of a face. -/
theorem nvert (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσ : σ ∈ piece Q (some F) w 1) (A : AtomOf (CPFVtx Q.B)) (hA : A ∈ σ) (hN : IsNAtom Q F A)
    (x : CPFVtx Q.B) (hx : x ∈ A.val) :
    (pieceT Q (some F) w 1 x).pt = grp Q w x.pt := by
  classical
  have hc : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hσ).2
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hc (Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi w hv
  obtain ⟨k,hk,hr⟩ := hN.2 x hx
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change (Fx Q.chi F (act Q.cs w (dact (1 : Equiv.Perm Q.B) x))).pt = grp Q w x.pt
  rw [hid]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _
    rw [F44.sx_eq Q.cs Q.chi _ hy, if_pos ⟨k,hk,hr⟩] <;> rfl
  | SR =>
    change (SRx Q.chi _).pt = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_pos ⟨k,hk,hr⟩] <;> rfl

/-- The sum of the points of an N-atom of a face of `K(F, w)` is fixed by `w`. -/
theorem atom_sum_fix (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσ : σ ∈ piece Q (some F) w 1) (A : AtomOf (CPFVtx Q.B)) (hA : A ∈ σ) (hN : IsNAtom Q F A) :
    grp Q w (∑ x ∈ A.val, x.pt) = ∑ x ∈ A.val, x.pt := by
  classical
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1 hA
  obtain ⟨v, hv, hev⟩ := Finset.mem_map.mp has
  have heq : v = A.val := congrArg AtomOf.val hev
  have hinv : A.val.image (pieceT Q (some F) w 1) = A.val := by
    rw [← heq]
    exact (Finset.mem_filter.mp hv).2.2.1
  have hinj : Set.InjOn (pieceT Q (some F) w 1) ↑A.val :=
    Finset.injOn_of_card_image_eq (by rw [hinv])
  rw [map_sum]
  calc ∑ x ∈ A.val, grp Q w x.pt = ∑ x ∈ A.val, (pieceT Q (some F) w 1 x).pt :=
        Finset.sum_congr rfl (fun x hx => (nvert Q F w σ hσ A hA hN x hx).symm)
    _ = ∑ y ∈ A.val.image (pieceT Q (some F) w 1), y.pt :=
        (Finset.sum_image (by intro a ha b hb h; exact hinj ha hb h)).symm
    _ = ∑ x ∈ A.val, x.pt := by rw [hinv]

/-- `p₀(σ)` is fixed by `w` for every face `σ` of `K(F, w)`. -/
theorem p0_fix (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσ : σ ∈ piece Q (some F) w 1) : grp Q w (p0 Q F σ) = p0 Q F σ := by
  classical
  unfold p0
  rw [map_sum]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
  exact atom_sum_fix Q F w σ hσ A hA1 hA2

theorem act_inj (Q : CoxFactor) (g : Q.G) : Function.Injective (act Q.cs g : CPFVtx Q.B → CPFVtx Q.B) := by
  intro x y h
  have h1 : (act Q.cs g x).root = (act Q.cs g y).root := congrArg CPFVtx.root h
  have h2 : (act Q.cs g x).pt = (act Q.cs g y).pt := congrArg CPFVtx.pt h
  change x.root = y.root at h1
  change grp Q g x.pt = grp Q g y.pt at h2
  have h3 : x.pt = y.pt := F16.Glue.geometricRepresentation_apply_injective Q.cs g h2
  exact F58.ProjApi.cpfvtx_eq h1 h3

theorem amap_inj (Q : CoxFactor) (g : Q.G) :
    Function.Injective (F43.Shared.amap (act Q.cs g) : AtomOf (CPFVtx Q.B) → AtomOf (CPFVtx Q.B)) := by
  classical
  intro A A' h
  have h1 : A.val.image (act Q.cs g) = A'.val.image (act Q.cs g) := congrArg AtomOf.val h
  have h2 : A.val = A'.val := Finset.image_injective (act_inj Q g) h1
  cases A
  cases A'
  exact congrArg AtomOf.mk h2

/-- `p₀` of the image of a face under the conjugation isomorphism is the image of `p₀`. -/
theorem p0_move (Q : CoxFactor) (F : F16.Refl) (g : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B))) :
    p0 Q F (U04Aux.moveFace Q g σ) = grp Q g (p0 Q F σ) := by
  classical
  unfold p0 U04Aux.moveFace
  rw [Finset.sum_filter, Finset.sum_filter, map_sum,
    Finset.sum_image (by intro a _ b _ h; exact amap_inj Q g h)]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  by_cases hN : IsNAtom Q F A
  · rw [if_pos ((U04Aux.moveAtom_negative Q F g A).2 hN), if_pos hN]
    change ∑ x ∈ A.val.image (act Q.cs g), x.pt = grp Q g (∑ x ∈ A.val, x.pt)
    rw [Finset.sum_image (by intro a _ b _ h; exact act_inj Q g h), map_sum]
    exact Finset.sum_congr rfl (fun x _ => rfl)
  · rw [if_neg (fun h => hN ((U04Aux.moveAtom_negative Q F g A).1 h)), if_neg hN, map_zero]

/-- a point fixed by `w` is moved into the closed chamber by an element that also puts `w` in normal form. -/
theorem NFDOM (Q : CoxFactor) (w : Q.G) (p : Q.B →₀ ℝ) (hpw : grp Q w p = p) :
    ∃ (g : Q.G) (L : Finset Q.B), IsNF Q L (g * w * g⁻¹) 1 ∧ grp Q g p ∈ F8.closedChamber Q.M := by
  classical
  letI := Fintype.ofFinite Q.G
  let U := LinearMap.ker (grp Q w - LinearMap.id)
  have hm (x : Q.B →₀ ℝ) : x ∈ U ↔ grp Q w x = x := by
    change (grp Q w - (LinearMap.id : Module.End ℝ (Q.B →₀ ℝ))) x = 0 ↔ _
    simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  obtain ⟨q1, hq1, hq1gen⟩ := F49.OptStab.exists_generic Q.cs U
  have hgen : ∀ g : Q.G, grp Q g q1 = q1 → ∀ x, grp Q w x = x → grp Q g x = x := by
    intro g hg x hx
    apply ((F49.stab_subspace Q.cs U g).2 ?_) x ((hm x).2 hx)
    let D : Submodule ℝ (Q.B →₀ ℝ) := Submodule.span ℝ {q1}
    have hD := (F49.stab_subspace Q.cs D g).1 (fun y hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change grp Q g (c • q1) = c • q1
      rw [map_smul, hg])
    apply Subgroup.closure_mono ?_ hD
    rintro t ⟨ht, hf⟩
    exact ⟨ht, hq1gen t ht (hf q1 (Submodule.subset_span (Set.mem_singleton q1)))⟩
  let G := F8.CoxeterMatrix.geometricForm Q.M
  let T1 : ℝ := ∑ g : Q.G, ∑ i : Q.B, |G (F8.simpleRoot i) (grp Q g q1)| / |G (F8.simpleRoot i) (grp Q g p)|
  let T2 : ℝ := ∑ g : Q.G, ∑ j : Q.B, |(q1 - grp Q g q1) j| / |(grp Q g p - p) j|
  have hT1 : ∀ g i, |G (F8.simpleRoot i) (grp Q g q1)| / |G (F8.simpleRoot i) (grp Q g p)| ≤ T1 := by
    intro g i
    calc _ ≤ ∑ i' : Q.B, |G (F8.simpleRoot i') (grp Q g q1)| / |G (F8.simpleRoot i') (grp Q g p)| :=
          Finset.single_le_sum (f := fun i' => |G (F8.simpleRoot i') (grp Q g q1)| / |G (F8.simpleRoot i') (grp Q g p)|)
            (fun _ _ => by positivity) (Finset.mem_univ i)
      _ ≤ T1 := Finset.single_le_sum
            (f := fun g' => ∑ i' : Q.B, |G (F8.simpleRoot i') (grp Q g' q1)| / |G (F8.simpleRoot i') (grp Q g' p)|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ g)
  have hT2 : ∀ g j, |(q1 - grp Q g q1) j| / |(grp Q g p - p) j| ≤ T2 := by
    intro g j
    calc _ ≤ ∑ j' : Q.B, |(q1 - grp Q g q1) j'| / |(grp Q g p - p) j'| :=
          Finset.single_le_sum (f := fun j' => |(q1 - grp Q g q1) j'| / |(grp Q g p - p) j'|)
            (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ T2 := Finset.single_le_sum
            (f := fun g' => ∑ j' : Q.B, |(q1 - grp Q g' q1) j'| / |(grp Q g' p - p) j'|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ g)
  have hT1n : 0 ≤ T1 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hT2n : 0 ≤ T2 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  set t : ℝ := 1 + T1 + T2 with ht_def
  have htpos : 0 < t := by linarith
  set q : Q.B →₀ ℝ := t • p + q1 with hq_def

  have hK1 : ∀ g : Q.G, grp Q g q = q → grp Q g p = p := by
    intro g hg
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, (grp Q g p - p) j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hne
      ext j
      have h := hcon j
      rw [Finsupp.sub_apply, sub_eq_zero] at h
      exact h
    have hq' : t • grp Q g p + grp Q g q1 = t • p + q1 := by
      rw [← map_smul, ← map_add]; exact hg
    have hcoord := congrArg (fun v : Q.B →₀ ℝ => v j) hq'
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hcoord
    have heq : t * (grp Q g p - p) j = (q1 - grp Q g q1) j := by
      rw [Finsupp.sub_apply, Finsupp.sub_apply]; linarith
    have ha : 0 < |(grp Q g p - p) j| := abs_pos.mpr hj
    have hb : t * |(grp Q g p - p) j| = |(q1 - grp Q g q1) j| := by
      rw [← heq, abs_mul, abs_of_pos htpos]
    have hkey : |(q1 - grp Q g q1) j| / |(grp Q g p - p) j| * |(grp Q g p - p) j| =
        |(q1 - grp Q g q1) j| := by
      field_simp
    have htt : t = |(q1 - grp Q g q1) j| / |(grp Q g p - p) j| :=
      mul_right_cancel₀ (ne_of_gt ha) (hb.trans hkey.symm)
    have := hT2 g j
    linarith

  have hK2 : ∀ g : Q.G, grp Q g q = q → grp Q g q1 = q1 := by
    intro g hg
    have h1 := hK1 g hg
    have hq' : t • grp Q g p + grp Q g q1 = t • p + q1 := by
      rw [← map_smul, ← map_add]; exact hg
    rw [h1] at hq'
    exact add_left_cancel hq'
  have hv : grp Q w q = q := by
    rw [hq_def, map_add, map_smul, hpw, (hm q1).1 hq1]
  have hfix : ∀ x, grp Q w x = x → ∀ g : Q.G, grp Q g q = q → grp Q g x = x :=
    fun x hx g hg => hgen g (hK2 g hg) x hx
  obtain ⟨g, S, hdom, hnf, _⟩ := U04Aux.normalize_at_vector_dom Q w q hv hfix
  refine ⟨g, S, hnf, ?_⟩
  intro i
  have hd := hdom i
  change 0 ≤ G (F8.simpleRoot i) (grp Q g q) at hd
  change 0 ≤ G (F8.simpleRoot i) (grp Q g p)
  rw [hq_def, map_add, map_smul, map_add, map_smul, smul_eq_mul] at hd
  by_contra hlt
  push_neg at hlt
  have hc : 0 < |G (F8.simpleRoot i) (grp Q g p)| := abs_pos.mpr (ne_of_lt hlt)
  have hab : |G (F8.simpleRoot i) (grp Q g p)| = -G (F8.simpleRoot i) (grp Q g p) := abs_of_neg hlt
  have hdd := le_abs_self (G (F8.simpleRoot i) (grp Q g q1))
  have h3 : t * |G (F8.simpleRoot i) (grp Q g p)| ≤ |G (F8.simpleRoot i) (grp Q g q1)| := by
    rw [hab]; nlinarith
  have hkey : |G (F8.simpleRoot i) (grp Q g q1)| / |G (F8.simpleRoot i) (grp Q g p)| *
      |G (F8.simpleRoot i) (grp Q g p)| = |G (F8.simpleRoot i) (grp Q g q1)| := by
    field_simp
  have h4 : t ≤ |G (F8.simpleRoot i) (grp Q g q1)| / |G (F8.simpleRoot i) (grp Q g p)| :=
    le_of_mul_le_mul_right (h3.trans hkey.symm.le) hc
  have := hT1 g i
  linarith

theorem EXD (Q : CoxFactor) (F : F16.Refl) : EXISTDOM Q F := by
  intro w σ hσ
  obtain ⟨g, L, hnf, hd⟩ := NFDOM Q w (sgnF F • p0 Q F σ) (by rw [map_smul, p0_fix Q F w σ hσ])
  refine ⟨g, L, hnf, ?_⟩
  rw [p0_move, ← map_smul]
  exact hd

/-- EXD without the sign: the sign of the frame is not needed for the existence half. -/
theorem EXD_nosign (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσ : σ ∈ piece Q (some F) w 1) :
    ∃ (g : Q.G) (L : Finset Q.B), IsNF Q L (g * w * g⁻¹) 1 ∧
      p0 Q F (U04Aux.moveFace Q g σ) ∈ F8.closedChamber Q.M := by
  obtain ⟨g, L, hnf, hd⟩ := NFDOM Q w (p0 Q F σ) (p0_fix Q F w σ hσ)
  refine ⟨g, L, hnf, ?_⟩
  rw [p0_move]
  exact hd

def DOMNEUT (Q : CoxFactor) (F : F16.Refl) : Prop :=
  ∀ (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (σ₀ : Finset (AtomOf (CPFVtx Q.B))),
    IsNF Q L u 1 → IsBlockOrder Q L tb → σ₀ ∈ piece Q (some F) u 1 →
      sgnF F • p0 Q F σ₀ ∈ F8.closedChamber Q.M → NEUT Q F u L tb σ₀

theorem grp_mul' (Q : CoxFactor) (a c : Q.G) (v : Q.B →₀ ℝ) : grp Q (a * c) v = grp Q a (grp Q c v) := by
  simp only [grp, map_mul] <;> rfl

theorem grp_one' (Q : CoxFactor) (v : Q.B →₀ ℝ) : grp Q 1 v = v := by
  simp [grp]

/-- A double sum of nonpositive terms is at most any one of its terms. -/
theorem sum_le_one {α β : Type*} (s : Finset α) (t : α → Finset β) (f : β → ℝ) (a : α) (ha : a ∈ s)
    (x : β) (hx : x ∈ t a) (hf : ∀ a ∈ s, ∀ y ∈ t a, f y ≤ 0) :
    ∑ a ∈ s, ∑ y ∈ t a, f y ≤ f x := by
  have i1 : -(f x) ≤ ∑ y ∈ t a, -(f y) :=
    Finset.single_le_sum (f := fun y => -(f y)) (fun y hy => by linarith [hf a ha y hy]) hx
  have i2 : ∑ y ∈ t a, -(f y) ≤ ∑ a' ∈ s, ∑ y ∈ t a', -(f y) :=
    Finset.single_le_sum (f := fun a' => ∑ y ∈ t a', -(f y))
      (fun a' ha' => Finset.sum_nonneg (fun y hy => by linarith [hf a' ha' y hy])) ha
  simp only [Finset.sum_neg_distrib] at i1 i2
  linarith

/-- The pairing of `α_k` with `c_w x_(-α_j)`, after the sign of the frame, is `-1/2` if `j = k` and `0` otherwise
(`j, k ∈ J`). -/
theorem term_eq (Q : CoxFactor) (F : F16.Refl) (k j : Q.B) (hk : InJ Q F k) (hj : InJ Q F j) :
    sgnF F * F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k)
      (grp Q (cw Q) (xv Q.chi (-F16.simpleRoot j))) = if k = j then -1/2 else 0 := by
  rw [U01Aux.xv_neg_simpleRoot_inJ Q F hj]
  cases F with
  | S =>
    have e1 : grp Q (cw Q) (U01Aux.signF F16.Refl.S • grp Q (U01Aux.qShift Q F16.Refl.S) (U01Aux.omega Q j)) =
        (1/2 : ℝ) • U01Aux.omega Q j := by
      rw [map_smul, ← grp_mul']
      have h : cw Q * U01Aux.qShift Q F16.Refl.S = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
      rw [h, grp_one']
      rfl
    rw [e1, map_smul, smul_eq_mul, U01Aux.form_omega]
    simp only [sgnF]
    split_ifs <;> norm_num
  | SR =>
    have e1 : grp Q (cw Q) (U01Aux.signF F16.Refl.SR • grp Q (U01Aux.qShift Q F16.Refl.SR) (U01Aux.omega Q j)) =
        (-(1/2) : ℝ) • U01Aux.omega Q j := by
      rw [map_smul]
      have h1 : grp Q (U01Aux.qShift Q F16.Refl.SR) (U01Aux.omega Q j) = U01Aux.omega Q j := by
        show grp Q 1 (U01Aux.omega Q j) = U01Aux.omega Q j
        exact grp_one' Q _
      rw [h1]
      have h2 : grp Q (cw Q) (U01Aux.omega Q j) = U01Aux.omega Q j := by
        show F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (U01Aux.omega Q j) = U01Aux.omega Q j
        rw [F44.Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
        intro i hi
        have hic : Q.chi.colour i = false := (Finset.mem_filter.mp hi).2
        have hij : i ≠ j := by
          rintro rfl
          have hj' : Q.chi.colour i = true := hj
          rw [hic] at hj'
          exact Bool.false_ne_true hj'
        rw [U01Aux.form_omega, if_neg hij, mul_zero, zero_smul]
      rw [h2]
      rfl
    rw [e1, map_smul, smul_eq_mul, U01Aux.form_omega]
    simp only [sgnF]
    split_ifs <;> norm_num

open Classical in
/-- The signed pairing of a vector with `p₀(σ)`, as a double sum over the vertices of the N-atoms. -/
theorem form_p0 (Q : CoxFactor) (F : F16.Refl) (σ : Finset (AtomOf (CPFVtx Q.B))) (c : ℝ) (β : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M β (c • p0 Q F σ) =
      ∑ A ∈ σ.filter (IsNAtom Q F), ∑ x ∈ A.val, c * F16.CoxeterMatrix.geometricForm Q.M β x.pt := by
  unfold p0
  rw [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [map_sum, Finset.mul_sum]

open Classical in
set_option maxHeartbeats 400000 in
/-- DMN: signed dominance of `p₀` forces the neutral atoms into `R` at every block, for every block order. -/
theorem DMN (Q : CoxFactor) (F : F16.Refl) : DOMNEUT Q F := by
  classical
  intro u L tb σ₀ hnf _ _ hdom b z hz S hS hsub A hA
  obtain ⟨hAσ, hAb⟩ := Finset.mem_inter.mp hA
  have hAN : IsNAtom Q F A := (Finset.mem_filter.mp hAb).2
  obtain ⟨x0, hx0⟩ := hAN.1
  obtain ⟨k, hk, hr⟩ := hAN.2 x0 hx0
  refine Finset.mem_filter.mpr ⟨hAb, k, ⟨x0, hx0, hr⟩, ?_⟩
  have hSb : S ∈ Ublk Q F u 1 L b := (Finset.mem_sdiff.mp hS).1
  obtain ⟨⟨g, hg, hzg⟩, _⟩ := hz
  have hfixN := U04Aux.fixed_N_of_vertex_formula Q F u L b (U04Aux.N_point Q F u L b)
  have hsheet := U04Aux.common_sheet_of_fixed_N Q F u L b hnf hfixN
  have hcw2 : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  -- the value of each term
  have hterm : ∀ A' ∈ σ₀, IsNAtom Q F A' → ∀ x ∈ A'.val, ∀ j, InJ Q F j → x.root = -F16.simpleRoot j →
      sgnF F * F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k)) x.pt =
        if k = j then -1/2 else 0 := by
    intro A' hA' hN x hx j hj hxr
    have hAb' : A' ∈ Ablk Q F u 1 L b :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSb, hsub hA'⟩, hN⟩
    have hxpt : x.pt = grp Q b (xv Q.chi x.root) := hsheet A' hAb' x hx
    have hxu : pLin Q u 1 x.pt = x.pt := hfixN A' hAb' x hx
    have hxL : ∀ i ∈ L, grp Q (Q.cs.simple i) x.pt = x.pt := ((hnf.2.2 x.pt).1 hxu).1
    have hgx : grp Q g x.pt = x.pt := U04Aux.parabolic_fixes Q L hxL hg
    have e : grp Q z (grp Q (cw Q) (xv Q.chi x.root)) = x.pt := by
      rw [hzg, grp_mul', ← grp_mul' Q (cw Q) (cw Q), hcw2, grp_one', grp_mul', ← hxpt, hgx]
    have hinv := F16.Glue.geometricForm_geometricRepresentation Q.cs z (F16.simpleRoot k)
      (grp Q (cw Q) (xv Q.chi x.root))
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k))
      (grp Q z (grp Q (cw Q) (xv Q.chi x.root))) =
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k) (grp Q (cw Q) (xv Q.chi x.root)) at hinv
    rw [e] at hinv
    rw [hinv, hxr]
    exact term_eq Q F k j hk hj
  -- the pairing of z α_k with the signed point is negative
  have hneg : F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k)) (sgnF F • p0 Q F σ₀) < 0 := by
    rw [form_p0]
    have hAf : A ∈ σ₀.filter (IsNAtom Q F) := Finset.mem_filter.mpr ⟨hAσ, hAN⟩
    have hle : ∀ A' ∈ σ₀.filter (IsNAtom Q F), ∀ y ∈ A'.val,
        sgnF F * F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k)) y.pt ≤ 0 := by
      intro A' hA' y hy
      obtain ⟨hA'σ, hA'N⟩ := Finset.mem_filter.mp hA'
      obtain ⟨j, hj, hyr⟩ := hA'N.2 y hy
      rw [hterm A' hA'σ hA'N y hy j hj hyr]
      split_ifs <;> norm_num
    have h0 := hterm A hAσ hAN x0 hx0 k hk hr
    rw [if_pos rfl] at h0
    have H := sum_le_one (σ₀.filter (IsNAtom Q F)) (fun A' => A'.val)
      (fun y => sgnF F * F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k)) y.pt) A hAf x0 hx0 hle
    have H' : (∑ A' ∈ σ₀.filter (IsNAtom Q F), ∑ y ∈ A'.val,
        sgnF F * F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k)) y.pt) ≤ -1/2 := by
      rw [← h0]; exact H
    linarith
  -- a root pairing negatively with a dominant vector is not positive: k is a right descent of z
  by_contra hnd
  have hnd' : ¬ Q.cs.length (z * Q.cs.simple k) < Q.cs.length z := hnd
  have hlt : Q.cs.length z < Q.cs.length (z * Q.cs.simple k) := by
    rcases Q.cs.length_mul_simple z k with h | h <;> omega
  have hpos := F8.nonneg_of_length_lt Q.cs z k hlt
  have hnn : 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (grp Q z (F16.simpleRoot k)) (sgnF F • p0 Q F σ₀) := by
    change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M _ _
    rw [F8.CH.form_eq_sum]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hpos i) (hdom i))
  linarith

theorem FRAME (Q : CoxFactor) (F : F16.Refl) (hE : EXISTDOM Q F) (hD : DOMNEUT Q F) : FRAMESTMT Q F := by
  intro w σ hσ _
  obtain ⟨g, L, hnf, hdom⟩ := hE w σ hσ
  refine ⟨g, L, hnf, fun tb htb => ?_⟩
  exact hD (g * w * g⁻¹) L tb _ hnf htb ((U04Aux.moveFace_piece Q F w g σ).2 hσ) hdom

theorem FRM (Q : CoxFactor) (F : F16.Refl) : FRAMESTMT Q F :=
  FRAME Q F (EXD Q F) (DMN Q F)

/-- the costar theorem for every nonempty face of `K(F, w)`, with the frame bridge discharged (one named
hypothesis left). -/
theorem COSTAR3 (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (σ : Finset (AtomOf (CPFVtx Q.B)))
    (hσK : σ ∈ Kfw Q.cs Q.chi F w) (hσ : σ.Nonempty) (hfree : FREEAT Q F w σ) :
    (∃ (m N : ℕ) (Fc τ : ℕ → Finset (AtomOf (CPFVtx Q.B))), LFCSK8P.IvD (Kfw Q.cs Q.chi F w) m N Fc τ ∧
        ∀ n < N, σ ⊆ Fc n → σ ⊆ τ n) ∧
      IsComplex (costar (Kfw Q.cs Q.chi F w) σ) ∧ Shellable (costar (Kfw Q.cs Q.chi F w) σ) ∧
        dim (costar (Kfw Q.cs Q.chi F w) σ) = dim (Kfw Q.cs Q.chi F w) :=
  COSTAR2U Q F w σ hσK hσ (FRM Q F) hfree

end LFFBCOST
