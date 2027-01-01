/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs
public import Library.Steps.Jshr
public import Library.Steps.P1listx
public import Library.Steps.P1signrs
public import Library.Steps.P1m2
public import Library.Steps.P1l43a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T62P

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- Theorem 6.2 of the earlier paper on shellings for the positive complex, every finite Coxeter system. -/
def T62POS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ σ : Finset (FussVtx B), σ ∈ P1T51B.cpfPos cs χ m → σ.Nonempty →
      (∃ (N : ℕ) (Fc τ : ℕ → Finset (FussVtx B)), LFR2A1.IvData (P1T51B.cpfPos cs χ m) (Fintype.card B) N Fc τ ∧
        ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) ∧
      IsComplex (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) ∧
      (∃ (N' : ℕ) (Fc' τ' : ℕ → Finset (FussVtx B)),
        LFR2A1.IvData (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) (Fintype.card B) N' Fc' τ') ∧
      SHL.Shellable (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) ∧
      dim (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) = dim (P1T51B.cpfPos cs χ m)

/-- Theorem 6.2 of the earlier paper on shellings for the positive complex. -/
def UNIT_P1T62P : Prop := T62POS

end P1T62P

namespace HXP1T62PAux

open F1 F16 F18 FUSS P1OF P1T51B
open HXP1T51BAux (mem_cpfPos_iff)
open scoped BigOperators

attribute [local instance] FussVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

set_option quotPrecheck false in
local notation "Prescribed(" K ", " n ", " s ")" =>
  ∃ (N : ℕ) (Fc τ : ℕ → _), LFR2A1.IvData K n N Fc τ ∧ ∀ i < N, s ⊆ Fc i → s ⊆ τ i

section Positive

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "Λ" => (B →₀ ℝ) × ℕ

omit [DecidableEq B] in
theorem positiveComplex (m : ℕ) : IsComplex (cpfPos cs χ m) := by
  classical
  constructor
  · apply (mem_cpfPos_iff χ).2
    refine ⟨∅, 1, (HXP1T51BAux.face_iff χ).2 ⟨Finset.empty_subset _, by simp⟩, by simp, ?_⟩
    exact Finset.image_empty _
  · intro S hS s hs
    obtain ⟨f, w, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hS
    obtain ⟨t, ht, rfl⟩ := P1FCP.sub_pf χ f w s hs
    exact (mem_cpfPos_iff χ).2 ⟨t, w, P1FCP.gammaP_sub χ m hf ht, fun a ha => hp a (ht ha), rfl⟩

omit [DecidableEq B] in
set_option maxHeartbeats 2000000 in
/-- Break position ties and list the positive facets in the exchanged order. -/
theorem positiveOrdering (m : ℕ) (hm : 1 ≤ m) :
    ∃ (ρ : Λ → ℕ), IsLabOrd cs (swapC χ) m ρ ∧
      ∃ (N : ℕ) (Cs : ℕ → Finset Λ) (ws : ℕ → W), IsPosList cs χ m ρ N Cs ws := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, IsLabOrd cs (swapC χ) m ρ := by
    classical
    let L := labelsM cs m
    let n := Fintype.card ↥L
    let e := Fintype.equivFin ↥L
    let tag (a : (B →₀ ℝ) × ℕ) := if h : a ∈ L then (e ⟨a, h⟩).val else 0
    let ρ (a : (B →₀ ℝ) × ℕ) := pos (swapC χ) m a * n + tag a
    have small (a) (ha : a ∈ L) : tag a < n := by
      simpa only [tag, dite_eq_left ha] using (e ⟨a, ha⟩).isLt
    have ordered (a) (ha : a ∈ L) (b) (hab : pos (swapC χ) m a < pos (swapC χ) m b) : ρ a < ρ b := calc
      ρ a < pos (swapC χ) m a * n + n := Nat.add_lt_add_left (small a ha) _
      _ = (pos (swapC χ) m a + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ pos (swapC χ) m b * n := Nat.mul_le_mul_right n hab
      _ ≤ ρ b := Nat.le_add_right _ _
    refine ⟨ρ, ?_, fun a ha b _ hab => ordered a ha b hab⟩
    intro a ha b hb hab
    have hp : pos (swapC χ) m a = pos (swapC χ) m b := by
      rcases lt_trichotomy (pos (swapC χ) m a) (pos (swapC χ) m b) with h | h | h
      · exact ((ordered a ha b h).ne hab).elim
      · exact h
      · exact ((ordered b hb a h).ne hab.symm).elim
    change pos (swapC χ) m a * n + tag a = pos (swapC χ) m b * n + tag b at hab
    rw [hp] at hab
    have ht := Nat.add_left_cancel hab
    simp only [tag, dite_eq_left (show a ∈ L from ha), dite_eq_left (show b ∈ L from hb)] at ht
    exact congrArg Subtype.val (e.injective (Fin.ext ht))
  refine ⟨ρ, hρ, ?_⟩
  let : Fintype W := Fintype.ofFinite W
  let pairs := (@Finset.filter _ (fun C : Finset Λ =>
      C.card = Fintype.card B ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (fun _ => Classical.propDecidable _) (gammaP χ m)) ×ˢ
    (Finset.univ : Finset W)
  have mem_pairs (q : Finset ((B →₀ ℝ) × ℕ) × W) :
      q ∈ pairs ↔ IsCl χ m q.1 ∧ ∀ a ∈ q.1, a.1 ∈ positiveRoots cs := by
    constructor
    · intro h
      obtain ⟨hg, hc, hp⟩ := P1FCP.mem_filter_any.mp (Finset.mem_product.mp h).1
      exact ⟨⟨hg, hc⟩, hp⟩
    · rintro ⟨⟨hg, hc⟩, hp⟩
      exact Finset.mem_product.mpr ⟨P1FCP.mem_filter_any.mpr ⟨hg, hc, hp⟩, P1FCP.mem_univ_any _⟩
  have sub_labels {C} (hc : IsCl χ m C) : C ⊆ labelsM cs m :=
    Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hc.1).1
  have H_labels {C} (hC : C ⊆ labelsM cs m) : C.image (P1T51B.H χ m) ⊆ labelsM cs m := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact HXP1T51BAux.Half.halfStep_mem_labels χ m hm a (hC ha)
  let ranks (C : Finset ((B →₀ ℝ) × ℕ)) := ((C.image (P1T51B.H χ m)).image ρ).sort (· ≤ ·)
  let number (z : W) := ((Fintype.equivFin W) z).val
  let key (q : Finset ((B →₀ ℝ) × ℕ) × W) := cs.length (q.2 * χ.prod false) :: number q.2 :: ranks q.1
  have hinj : Set.InjOn key ↑pairs := by
    intro q hq q' hq' h
    obtain ⟨hz, hr⟩ := List.cons.inj (List.cons.inj h).2
    have hl := sub_labels ((mem_pairs q).mp hq).1
    have hl' := sub_labels ((mem_pairs q').mp hq').1
    have hH : q.1.image (P1T51B.H χ m) = q'.1.image (P1T51B.H χ m) := by
      apply (Finset.image_eq_image_iff_of_injOn hρ.1 (H_labels hl) (H_labels hl')).mp
      simpa only [ranks, Finset.sort_toFinset] using congrArg List.toFinset hr
    apply Prod.ext
    · exact (Finset.image_eq_image_iff_of_injOn (HXP1T51BAux.halfStep_injOn χ hm) hl hl').mp hH
    · exact (Fintype.equivFin W).injective (Fin.ext hz)
  obtain ⟨N, q, hmem, hcov, huniq, hord⟩ := HXP1LISTXAux.enumerateByKey pairs (∅, 1) key hinj
  refine ⟨N, fun i => (q i).1, fun i => (q i).2, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_pairs (q i)).mp (hmem i hi)
  · intro C w hC hpos
    obtain ⟨i, hi, heq⟩ := hcov (C, w) ((mem_pairs (C, w)).mpr ⟨hC, hpos⟩)
    exact ⟨i, hi, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro i hi j hj hC hz
    exact huniq i hi j hj (Prod.ext hC hz)
  · intro i j hij hj
    have h := hord i j hij hj
    change List.Lex (· < ·) (cs.length ((q i).2 * χ.prod false) :: number (q i).2 :: ranks (q i).1)
      (cs.length ((q j).2 * χ.prod false) :: number (q j).2 :: ranks (q j).1) at h
    refine ⟨List.head_le_of_lt h, ?_⟩
    intro hz
    change (q i).2 = (q j).2 at hz
    rw [hz] at h
    have hh : List.Lex (· < ·) (ranks (q i).1) (ranks (q j).1) :=
      List.lex_cons_iff.mp (List.lex_cons_iff.mp h)
    exact hh

/-- The restriction labels of the positive intervals map to exactly the exchanged wall labels. -/
theorem positiveIntervals (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ) {N : ℕ} {Cs : ℕ → Finset Λ} {ws : ℕ → W}
    (hL : IsPosList cs χ m ρ N Cs ws) :
    ∃ R : ℕ → Finset Λ,
      (∀ i < N, R i ⊆ Cs i ∧ (R i).image (H χ m) =
        Tset cs (swapC χ) m ρ ((Cs i).image (H χ m)) (ws i * χ.prod false)) ∧
      LFR2A1.IvData (cpfPos cs χ m) (Fintype.card B) N
        (fun i => pf χ (Cs i) (ws i)) (fun i => pf χ (R i) (ws i)) := by
  classical
  let h := H χ m
  let T i := Tset cs (swapC χ) m ρ ((Cs i).image h) (ws i * χ.prod false)
  let R i := (Cs i).filter (fun a => h a ∈ T i)
  have sub (i) : R i ⊆ Cs i := Finset.filter_subset _ _
  have imageR (i) : (R i).image h = T i := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (P1FCP.Tset_sub cs _ _ _ _ _ hx)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hx⟩)
  obtain ⟨hfacet, hcover⟩ := P1T51B.unitProof_P1T51B B W M cs hirr χ m hm ρ hρ N Cs ws hL
  refine ⟨R, fun i _ => ⟨sub i, imageR i⟩, fun i hi => ?_, hcover⟩
  obtain ⟨hC, hp⟩ := hL.1 i hi
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hG := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  refine ⟨(hfacet i hi).1, (P1FCP.pf_sub_iff χ _ _ _).2 (sub i), ?_⟩
  intro S hS
  obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ (Cs i) (ws i) S hS
  have hmem := (mem_cpfPos_iff χ (m := m)).2
    ⟨f, ws i, P1FCP.gammaP_sub χ m hC.1 hf, fun a ha => hp a (hf ha), rfl⟩
  rw [and_iff_right hmem, P1FCP.pf_sub_iff,
    HXP1T51BAux.positive_new_iff χ hirr hm hρ hL hi hf,
    HXP1T51BAux.restriction_criterion (swapC χ) hirr hm hρ hG (Finset.image_subset_image hf)]
  change T i ⊆ f.image h ↔ R i ⊆ f
  rw [← imageR]
  exact HXP1T51BAux.halfStep_image_subset χ hm ((sub i).trans hCL) (hf.trans hCL)

omit [DecidableEq B] in
/-- The group action preserves the positive labels and translates the positive intervals. -/
theorem translatePositive {m N : ℕ} (C R : ℕ → Finset Λ) (w : ℕ → W) (k : W)
    (hi : LFR2A1.IvData (cpfPos cs χ m) (Fintype.card B) N
      (fun i => pf χ (C i) (w i)) (fun i => pf χ (R i) (w i))) :
    LFR2A1.IvData (cpfPos cs χ m) (Fintype.card B) N
      (fun i => pf χ (C i) (k * w i)) (fun i => pf χ (R i) (k * w i)) := by
  classical
  have forward (u : W) {s} (hs : s ∈ cpfPos cs χ m) :
      s.image (P1FCP.tk cs u) ∈ cpfPos cs χ m := by
    obtain ⟨f, v, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hs
    exact (mem_cpfPos_iff χ).2 ⟨f, u * v, hf, hp, P1FCP.pf_mul cs χ f u v⟩
  have back (s : Finset (FussVtx B)) : (s.image (P1FCP.tk cs k)).image (P1FCP.tk cs k⁻¹) = s := by
    rw [Finset.image_image]
    have e : P1FCP.tk cs k⁻¹ ∘ P1FCP.tk cs k = id := by
      funext v
      cases v
      simp [P1FCP.tk]
    simp [e]
  have hv := P1FCP.ivData_map (P1FCP.tk cs k) (P1FCP.tk_inj cs k) (cpfPos cs χ m)
    (fun s => ⟨forward k, fun hs => back s ▸ forward k⁻¹ hs⟩) (by
      intro s hs
      obtain ⟨f, v, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hs
      exact ⟨pf χ f (k⁻¹ * v), by rw [← P1FCP.pf_mul, mul_inv_cancel_left]⟩) _ _ _ _ hi
  simpa only [← P1FCP.pf_mul] using hv

/-- Apply the wall inequality to the face in its exchanged point frame. -/
theorem irreduciblePrescribed (hirr : IsIrreducible M) (m : ℕ) (hm : 1 ≤ m)
    (s : Finset (FussVtx B)) (hs : s ∈ cpfPos cs χ m) :
    Prescribed(cpfPos cs χ m, Fintype.card B, s) := by
  classical
  obtain ⟨f, v, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hs
  obtain ⟨ρ, hρ, N, Cs, ws, hL⟩ := positiveOrdering cs χ m hm
  obtain ⟨R, hR, hiv⟩ := positiveIntervals cs χ hirr hm hρ hL
  let s' := pf (swapC χ) (f.image (H χ m)) (v * χ.prod false)
  let u := P1FCP.vSig (fun _ => 1) s'
  obtain ⟨w, hw⟩ := F24.Glue.exists_mem_closedChamber cs u
  let k := w⁻¹
  have hk : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs k⁻¹ u) := by
    have hw' : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs w u) :=
      (F24.Glue.mem_closedChamber_iff M _).1 hw
    simpa only [k, inv_inv] using hw'
  refine ⟨N, _, _, translatePositive cs χ Cs R ws k hiv, ?_⟩
  intro i hi hs
  obtain ⟨hRC, hRT⟩ := hR i hi
  have hC := (hL.1 i hi).1
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hfl := ((HXP1T51BAux.face_iff χ).1 hf).1
  have hG := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hs' := (HXP1T51BAux.transported_subset χ hm hfl hCL hp v (k * ws i)).1 hs
  have hcore := P1FCP.core cs hirr (swapC χ) m hm ρ (fun _ => 1) P1MIN2.l44_proved
    (P1SIGN.unitProof_P1SIGN B W M cs hirr (swapC χ) m hm ρ hρ) s' k hk _ hG _ hs'
  apply (HXP1T51BAux.transported_subset χ hm hfl (hRC.trans hCL) hp v (k * ws i)).2
  rw [hRT]
  simpa only [mul_assoc, inv_mul_cancel_left] using hcore

end Positive

/-- In a product, the tuple of the first containing facets is below every other
containing tuple in the coordinatewise order. Any linear extension therefore
preserves the restriction intervals and the prescription in every factor. -/
theorem productIntervals {r : ℕ} {V : Type} [LinearOrder V] {X : Fin r → Type}
    [∀ j, LinearOrder (X j)] (K : Finset (Finset V)) (A : ∀ j, Finset (Finset (X j)))
    (n : Fin r → ℕ) (pack : (∀ j, Finset (X j)) → Finset V)
    (hK : IsComplex K)
    (image_iff : ∀ S, S ∈ K ↔ ∃ s, (∀ j, s j ∈ A j) ∧ pack s = S)
    (subset_iff : ∀ s t, (∀ j, s j ∈ A j) → (∀ j, t j ∈ A j) →
      (pack s ⊆ pack t ↔ ∀ j, s j ⊆ t j))
    (card_eq : ∀ s, (∀ j, s j ∈ A j) → (pack s).card = ∑ j, (s j).card)
    (localShell : ∀ j s, s ∈ A j → Prescribed(A j, n j, s))
    (σ : Finset V) (hσ : σ ∈ K) : Prescribed(K, ∑ j, n j, σ) := by
  classical
  obtain ⟨s₀, hs₀, rfl⟩ := (image_iff _).1 hσ
  choose N F R iv prescribed using fun j => localShell j (s₀ j) (hs₀ j)
  let I := ∀ j, Fin (N j)
  let weight (q : I) := ∑ j, (q j).val
  let serial := Fintype.equivFin I
  let key (q : I) := [weight q, (serial q).val]
  have inj : Function.Injective key := by
    intro a b h
    exact serial.injective (Fin.ext (List.cons.inj (List.cons.inj h).2).1)
  choose b hb _ using fun j => (iv j).2 _ (hs₀ j)
  let base : I := fun j => ⟨b j, hb j⟩
  obtain ⟨count, p, _, cover, uniq, ord⟩ :=
    HXP1LISTXAux.enumerateByKey (Finset.univ : Finset I) base key inj.injOn
  have extension {a d : ℕ} (ha : a < count) (hd : d < count)
      (had : ∀ j, p a j ≤ p d j) : a ≤ d := by
    by_cases he : p a = p d
    · exact (uniq a ha d hd he).le
    obtain ⟨j, hj⟩ : ∃ j, p a j < p d j := by
      by_contra! h
      exact he (funext fun j => le_antisymm (had j) (h j))
    have hw : weight (p a) < weight (p d) :=
      Finset.sum_lt_sum (fun i _ => show (p a i).val ≤ (p d i).val from had i)
        ⟨j, Finset.mem_univ _, hj⟩
    by_contra! hda
    have hkey := ord d a hda ha
    exact (not_le_of_gt hw) (List.head_le_of_lt hkey)
  let fac (q : I) (j : Fin r) := F j (q j).val
  let res (q : I) (j : Fin r) := R j (q j).val
  have bounds (q : I) (j : Fin r) := (iv j).1 _ (q j).isLt
  have hf (q : I) (j : Fin r) : fac q j ∈ A j :=
    (LFR2A1.mem_of_interval (iv j) (q j).isLt (bounds q j).2.1 (fun _ h => h)).1
  have hr (q : I) (j : Fin r) : res q j ∈ A j :=
    (LFR2A1.mem_of_interval (iv j) (q j).isLt (fun _ h => h) (bounds q j).2.1).1
  refine ⟨count, fun i => pack (fac (p i)), fun i => pack (res (p i)), ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    let q := p i
    refine ⟨(card_eq _ (hf q)).trans (Finset.sum_congr rfl fun j _ => (bounds q j).1),
      (subset_iff _ _ (hr q) (hf q)).2 (fun j => (bounds q j).2.1), ?_⟩
    intro S hS
    have hSK := hK.2 _ ((image_iff _).2 ⟨_, hf q, rfl⟩) _ hS
    obtain ⟨s, hs, rfl⟩ := (image_iff _).1 hSK
    have hsq := (subset_iff _ _ hs (hf q)).1 hS
    constructor
    · rintro ⟨_, hnew⟩
      choose l hl hR hF hmin using fun j => LFR2A1.first_interval (iv j) (hs j)
      let u : I := fun j => ⟨l j, hl j⟩
      obtain ⟨a, ha, ea⟩ := cover u (Finset.mem_univ _)
      have hab : a ≤ i := extension ha hi (fun j => by
        rw [ea]
        exact le_of_not_gt (fun h => hmin j _ h (hsq j)))
      have hsu := (subset_iff _ _ hs (hf u)).2 hF
      obtain rfl : a = i := hab.antisymm (le_of_not_gt (fun h => hnew a h (by
        change pack s ⊆ pack (fac (p a))
        rwa [ea])))
      change pack (res (p a)) ⊆ pack s
      rw [ea]
      exact (subset_iff _ _ (hr u) hs).2 hR
    · intro hRS
      have hR := (subset_iff _ _ (hr q) hs).1 hRS
      refine ⟨(image_iff _).2 ⟨s, hs, rfl⟩, ?_⟩
      intro a hai hsa
      have hfa := (subset_iff _ _ hs (hf (p a))).1 hsa
      apply (not_le_of_gt hai) (extension hi (hai.trans hi) ?_)
      intro j
      exact le_of_not_gt fun h =>
        (LFR2A1.mem_of_interval (iv j) (q j).isLt (hR j) (hsq j)).2 _ h (hfa j)
  · intro S hS
    obtain ⟨s, hs, rfl⟩ := (image_iff _).1 hS
    choose l hl hF using fun j => (iv j).2 _ (hs j)
    let q : I := fun j => ⟨l j, hl j⟩
    obtain ⟨i, hi, he⟩ := cover q (Finset.mem_univ _)
    refine ⟨i, hi, ?_⟩
    change pack s ⊆ pack (fac (p i))
    rw [he]
    exact (subset_iff _ _ hs (hf q)).2 hF
  · intro i hi hsub
    have h := (subset_iff _ _ hs₀ (hf (p i))).1 hsub
    exact (subset_iff _ _ hs₀ (hr (p i))).2
      (fun j => prescribed j _ (p i j).isLt (h j))

section Components

set_option quotPrecheck false

open F49.ProdApiAuxBlock HXP1L43AAux
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {P : ParaPres B W}

local notation "joined(" f ", " e ")" => Finset.univ.biUnion (fun j => (f j).image (e j))
local notation "embedV(" e ")" =>
  (fun v : FussVtx _ => (⟨Finsupp.mapDomain e v.root, v.colour, Finsupp.mapDomain e v.pt⟩ : FussVtx _))
local notation "labelsOf(" P ")" => (fun j => liftLab ((P).e j))
local notation "verticesOf(" P ")" => (fun j => embedV((P).e j))

/-- Positive label faces split into their irreducible components. -/
theorem componentLabels (h : PD cs χ P) (m : ℕ) (hm : 1 ≤ m) (f : Finset ((B →₀ ℝ) × ℕ)) :
    (f ∈ gammaP χ m ∧ ∀ a ∈ f, a.1 ∈ positiveRoots cs) ↔
      ∃ s : ∀ j, Finset (((P.Q j).B →₀ ℝ) × ℕ),
        (∀ j, s j ∈ gammaP (P.Q j).chi m ∧ ∀ a ∈ s j, a.1 ∈ positiveRoots (P.Q j).cs) ∧
        joined(s, labelsOf(P)) = f := by
  classical
  let P' : ParaPres B W := { P with Q := fun j => { P.Q j with chi := P1F1.swapC (P.Q j).chi } }
  have h' : PD cs (P1F1.swapC χ) P' :=
    ⟨h.gen, h.mat, fun j i => congrArg Bool.not (h.col j i), h.inj, h.cross, h.cov⟩
  have liftpos (j) {a : ((P.Q j).B →₀ ℝ) × ℕ} (ha : a ∈ labelsM (P.Q j).cs m) :
      (liftLab (P.e j) a).1 ∈ positiveRoots cs ↔ a.1 ∈ positiveRoots (P.Q j).cs :=
    pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) ((label_iff _ m _).1 ha).1
  have same (j) {a b : ((P.Q j).B →₀ ℝ) × ℕ}
      (ha : a ∈ labelsM (P.Q j).cs m) (hb : b ∈ labelsM (P.Q j).cs m) :
      CompatP χ m (liftLab (P.e j) a) (liftLab (P.e j) b) ↔ CompatP (P.Q j).chi m a b :=
    (compat_swap χ m _ _).trans ((compat_same h' j m hm ha hb).trans (compat_swap _ m a b).symm)
  constructor
  · rintro ⟨hf, hp⟩
    obtain ⟨hfl, hc⟩ := (HXP1T51BAux.face_iff χ).1 hf
    let s (j : Fin P.r) := (labelsM (P.Q j).cs m).filter fun a => liftLab (P.e j) a ∈ f
    refine ⟨s, ?_, ?_⟩
    · intro j
      refine ⟨(HXP1T51BAux.face_iff _).2 ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · intro a ha b hb hab
        obtain ⟨hal, haf⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbl, hbf⟩ := Finset.mem_filter.mp hb
        exact (same j hal hbl).1 (hc _ haf _ hbf ((lift_injective (h.e_inj j)).ne hab))
      · intro a ha
        obtain ⟨hal, haf⟩ := Finset.mem_filter.mp ha
        exact (liftpos j hal).1 (hp _ haf)
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, s, Finset.mem_filter]
      constructor
      · rintro ⟨j, b, ⟨_, hb⟩, rfl⟩
        exact hb
      · intro ha
        obtain ⟨j, b, hb, rfl⟩ := label_cover h m (hfl ha)
        exact ⟨j, b, ⟨hb, ha⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have parts (j) := (HXP1T51BAux.face_iff _).1 (hs j).1
    have locate (a) (ha : a ∈ joined(s, labelsOf(P))) :
        ∃ j b, b ∈ s j ∧ liftLab (P.e j) b = a := by
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] using ha
    refine ⟨(HXP1T51BAux.face_iff χ).2 ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨j, b, hb, rfl⟩ := locate _ ha
      have hbl := (parts j).1 hb
      exact (lift_label_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) m b ((label_iff _ m _).1 hbl).1).2 hbl
    · intro a ha b hb hab
      obtain ⟨j, x, hx, rfl⟩ := locate _ ha
      obtain ⟨k, y, hy, rfl⟩ := locate _ hb
      by_cases eq : j = k
      · subst k
        exact (same j ((parts j).1 hx) ((parts j).1 hy)).2
          ((parts j).2 x hx y hy (fun e => hab (congrArg _ e)))
      · exact (compat_swap χ m _ _).2
          (compat_different h' eq m hm ((parts j).1 hx) ((parts k).1 hy))
    · intro a ha
      obtain ⟨j, b, hb, rfl⟩ := locate _ ha
      exact (liftpos j ((parts j).1 hb)).2 ((hs j).2 b hb)

/-- Assemble the labelled points using the action on each component. -/
theorem componentPoints (h : PD cs χ P) (w : W) (g : ∀ j, (P.Q j).G)
    (hw : ∀ j v, CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain (P.e j) v) =
      Finsupp.mapDomain (P.e j) (CoxeterSystem.geometricRepresentation (P.Q j).cs (g j) v))
    (s : ∀ j, Finset (((P.Q j).B →₀ ℝ) × ℕ)) :
    pf χ (joined(s, labelsOf(P))) w =
      joined((fun j => pf (P.Q j).chi (s j) (g j)), verticesOf(P)) := by
  classical
  rw [P1FCP.pf_eq, Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro j _
  change ((s j).image (liftLab (P.e j))).image (P1FCP.vtxL cs χ w) =
    (pf (P.Q j).chi (s j) (g j)).image embedV(P.e j)
  rw [P1FCP.pf_eq, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro a _
  have hlam : TWU.lamV χ (Finsupp.mapDomain (P.e j) a.1) =
      Finsupp.mapDomain (P.e j) (TWU.lamV (P.Q j).chi a.1) := by
    rw [LD1Aux.lam_eq_cw_xv cs χ, LD1Aux.lam_eq_cw_xv (P.Q j).cs (P.Q j).chi, xv_block h, prod_block h]
  exact congrArg (fun y => (⟨Finsupp.mapDomain (P.e j) a.1, a.2, y⟩ : FussVtx B))
    ((congrArg (CoxeterSystem.geometricRepresentation cs w) hlam).trans (hw j _))

theorem componentFaces (h : PD cs χ P) (m : ℕ) (hm : 1 ≤ m) (S : Finset (FussVtx B)) :
    S ∈ cpfPos cs χ m ↔ ∃ s : ∀ j, Finset (FussVtx (P.Q j).B),
      (∀ j, s j ∈ cpfPos (P.Q j).cs (P.Q j).chi m) ∧ joined(s, verticesOf(P)) = S := by
  classical
  constructor
  · intro hS
    obtain ⟨f, w, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hS
    obtain ⟨f', h', rfl⟩ := (componentLabels h m hm f).1 ⟨hf, hp⟩
    obtain ⟨g, hg⟩ := tuple_exists h w
    exact ⟨fun j => pf (P.Q j).chi (f' j) (g j),
      fun j => (mem_cpfPos_iff _).2 ⟨f' j, g j, (h' j).1, (h' j).2, rfl⟩,
      (componentPoints h w g hg f').symm⟩
  · rintro ⟨s, hs, rfl⟩
    choose f g hγ hp he using fun j => (mem_cpfPos_iff (P.Q j).chi).1 (hs j)
    have hf := (componentLabels h m hm _).2 ⟨f, fun j => ⟨hγ j, hp j⟩, rfl⟩
    refine (mem_cpfPos_iff χ).2 ⟨_, pelt P g, hf.1, hf.2, ?_⟩
    rw [componentPoints h _ g (pelt_act h g)]
    simp_rw [he]

omit [DecidableEq B] in
theorem positiveRootOfVertex {m : ℕ} {s : Finset (FussVtx B)} (hs : s ∈ cpfPos cs χ m)
    {v : FussVtx B} (hv : v ∈ s) : v.root ∈ positiveRoots cs := by
  obtain ⟨f, w, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hs
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
  exact hp a ha

theorem allPrescribed (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (σ : Finset (FussVtx B)) (hσ : σ ∈ cpfPos cs χ m) :
    Prescribed(cpfPos cs χ m, Fintype.card B, σ) := by
  classical
  obtain ⟨P, h, _, hcard, _⟩ := HXRF.U22tAux.component_presentation cs χ
  let A (j : Fin P.r) := cpfPos (P.Q j).cs (P.Q j).chi m
  let pack (s : ∀ j, Finset (FussVtx (P.Q j).B)) := joined(s, verticesOf(P))
  have inj (j : Fin P.r) : Function.Injective embedV(P.e j) := by
    rintro ⟨x, k, y⟩ ⟨x', k', y'⟩ e
    have h₁ := Finsupp.mapDomain_injective (h.e_inj j) (congrArg FussVtx.root e)
    have h₂ := congrArg FussVtx.colour e
    have h₃ := Finsupp.mapDomain_injective (h.e_inj j) (congrArg FussVtx.pt e)
    rw [FussVtx.mk.injEq]
    exact ⟨h₁, h₂, h₃⟩
  have factor {j k : Fin P.r} {s} (hs : s ∈ A j) {v : FussVtx (P.Q j).B} (hv : v ∈ s)
      (y : FussVtx (P.Q k).B) (he : embedV(P.e j) v = embedV(P.e k) y) : j = k :=
    block_eq h ((F16.mem_aPos _ _).2 (Or.inl (positiveRootOfVertex hs hv))) (congrArg FussVtx.root he)
  rw [← hcard]
  apply productIntervals (cpfPos cs χ m) A (fun j => Fintype.card (P.Q j).B) pack
    (positiveComplex cs χ m) (componentFaces h m hm) _ _ _ σ hσ
  · intro s t hs ht
    constructor
    · intro hst j v hv
      have hx : embedV(P.e j) v ∈ pack s :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (hst hx)
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hk
      obtain rfl := factor (hs j) hv y he.symm
      exact inj j he ▸ hy
    · intro hst v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.image_subset_image (hst j) hj⟩
  · intro s hs
    dsimp only [pack]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (inj j)
    · intro j _ k _ hjk
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hw
      exact hjk (factor (hs j) hx y he.symm)
  · intro j s hs
    exact irreduciblePrescribed (P.Q j).cs (P.Q j).chi (P.Q j).irr m hm s hs

end Components

end HXP1T62PAux

theorem P1T62P.unitProof_P1T62P : P1T62P.UNIT_P1T62P := by
  intro B W _ _ M _ _ cs χ m hm σ hσ hne
  let _ := FUSS.FussVtx.linearOrder B
  obtain ⟨N, Fc, τ, hiv, hp⟩ := HXP1T62PAux.allPrescribed cs χ m hm σ hσ
  obtain ⟨_, _, ⟨N', _, _, _, _, hc⟩, hx, hsh, hd⟩ :=
    LFR2A1.A1_shelling_criterion _ _ N Fc τ σ (HXP1T62PAux.positiveComplex cs χ m) hiv hσ hne hp
  exact ⟨⟨N, Fc, τ, hiv, hp⟩, hx, ⟨N', _, _, hc⟩, hsh, hd⟩
