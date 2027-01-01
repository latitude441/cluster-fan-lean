/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Defs
public import Library.Base001.Chain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6.Cert

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- membership in a cap link, unfolded. -/
theorem mem_capLink {Δ : Finset (Finset V)} {C τ σ : Finset V} :
    σ ∈ capLink Δ C τ ↔ (σ ∈ Δ ∧ Disjoint σ τ ∧ σ ∪ τ ∈ Δ) ∧ Disjoint σ C := by
  simp only [capLink, link, Finset.mem_filter]

/-- a cap link is a set of faces of `Δ`. -/
theorem capLink_sub {Δ : Finset (Finset V)} {C τ : Finset V} : capLink Δ C τ ⊆ Δ :=
  fun _ h => (mem_capLink.1 h).1.1

/-- (suggested): a cap link is down-closed (for every `τ`, when `Δ` is). -/
theorem capLink_down (Δ : Finset (Finset V)) (C τ : Finset V) (hΔ : IsComplex Δ) :
    ∀ s ∈ capLink Δ C τ, ∀ t, t ⊆ s → t ∈ capLink Δ C τ := by
  intro s hs t hts
  obtain ⟨⟨hsΔ, hsτ, hsuΔ⟩, hsC⟩ := mem_capLink.1 hs
  exact mem_capLink.2 ⟨⟨hΔ.2 s hsΔ t hts, hsτ.mono_left hts,
    hΔ.2 _ hsuΔ _ (Finset.union_subset_union hts (le_refl τ))⟩, hsC.mono_left hts⟩

omit [LinearOrder V] in
/-- the faces of a subset are faces. -/
theorem faces_mono {L Δ : Finset (Finset V)} (hL : L ⊆ Δ) (q : ℤ) : faces L q ⊆ faces Δ q := by
  intro s hs
  simp only [faces, Finset.mem_filter] at hs ⊢
  exact ⟨hL hs.1, hs.2⟩

/-- the coefficient of a `Finset` `s` in a chain `c` of `L` (zero off the `q`-faces of `L`). -/
def ev (L : Finset (Finset V)) (q : ℤ) (c : Chains L q) (s : Finset V) : ℤ :=
  if h : s ∈ faces L q then c ⟨s, h⟩ else 0

/-- the value of a chain at one of its own faces. -/
theorem ev_self (L : Finset (Finset V)) (q : ℤ) (c : Chains L q) (σ : faces L q) :
    ev L q c σ = c σ := by
  unfold ev
  rw [dite_eq_left σ.2]

/-- `extZero` read through `ev`. -/
theorem extZero_apply_ev (L Δ : Finset (Finset V)) (q : ℤ) (c : Chains L q) (t : faces Δ q) :
    extZero L Δ q c t = ev L q c t := by
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, ev]

/-- `coneChain` read through `ev`. -/
theorem cone_apply_ev (L Δ : Finset (Finset V)) (τ : Finset V) (q m : ℤ) (c : Chains L q)
    (t : faces Δ m) :
    coneChain L Δ τ q m c t = if τ ⊆ (t : Finset V) then ev L q c ((t : Finset V) \ τ) else 0 := by
  simp only [coneChain, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : τ ⊆ (t : Finset V)
  · rw [ite_eq_left h1]
    by_cases h2 : (t : Finset V) \ τ ∈ faces L q
    · rw [dite_eq_left ⟨h1, h2⟩]
      unfold ev
      rw [dite_eq_left h2]
    · rw [dite_eq_right (fun h => h2 h.2)]
      unfold ev
      rw [dite_eq_right h2]
  · rw [ite_eq_right h1, dite_eq_right (fun h => h1 h.1)]

/-- equal extensions by zero have equal coefficients everywhere. -/
theorem ev_congr {Δ L L' : Finset (Finset V)} (hL : L ⊆ Δ) (hL' : L' ⊆ Δ) {q : ℤ} {c : Chains L q}
    {c' : Chains L' q} (h : extZero L Δ q c = extZero L' Δ q c') (s : Finset V) :
    ev L q c s = ev L' q c' s := by
  by_cases hs : s ∈ faces Δ q
  · have e := congrFun h ⟨s, hs⟩
    rw [extZero_apply_ev, extZero_apply_ev] at e
    exact e
  · have h1 : s ∉ faces L q := fun h1 => hs (faces_mono hL q h1)
    have h2 : s ∉ faces L' q := fun h2 => hs (faces_mono hL' q h2)
    unfold ev
    rw [dite_eq_right h1, dite_eq_right h2]

/-- (suggested): `coneChain` depends only on the chain extended by zero to `Δ`. -/
theorem coneChain_congr (Δ L L' : Finset (Finset V)) (hL : L ⊆ Δ) (hL' : L' ⊆ Δ) (τ : Finset V) (q m : ℤ)
    (c : Chains L q) (c' : Chains L' q) (h : extZero L Δ q c = extZero L' Δ q c') :
    coneChain L Δ τ q m c = coneChain L' Δ τ q m c' := by
  funext t
  rw [cone_apply_ev, cone_apply_ev, ev_congr hL hL' h]

/-- the coefficient of `[t]` in `∂[s]`, on the underlying `Finset`s (the entry `bdMatrix _ _ _ t s`). -/
def bdM (s t : Finset V) : ℤ :=
  ∑ x ∈ s, if s.erase x = t then sign s x else 0

/-- Auxiliary statement. -/
theorem bd_apply (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) (t : faces K n) :
    bd K m n c t = ∑ s : faces K m, bdM (s : Finset V) (t : Finset V) * c s := by
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rfl

/-- reindexing a sum against a cone along `σ ↦ τ ∪ σ`. -/
theorem cone_sum (L Δ : Finset (Finset V)) (τ : Finset V) (q m : ℤ)
    (hσ : ∀ σ ∈ L, Disjoint σ τ ∧ σ ∪ τ ∈ Δ) (hm : m = q + (τ.card : ℤ)) (g : Finset V → ℤ)
    (c : Chains L q) :
    ∑ s : faces Δ m, g s * coneChain L Δ τ q m c s = ∑ σ : faces L q, g (τ ∪ (σ : Finset V)) * c σ := by
  have hmem : ∀ σ : faces L q, τ ∪ (σ : Finset V) ∈ faces Δ m := by
    intro σ
    have h2 := σ.2
    simp only [faces, Finset.mem_filter] at h2 ⊢
    obtain ⟨hd, hu⟩ := hσ _ h2.1
    refine ⟨by rw [Finset.union_comm]; exact hu, ?_⟩
    rw [Finset.card_union_of_disjoint hd.symm]
    push_cast
    rw [hm]
    linarith [h2.2]
  have hdis : ∀ σ : faces L q, Disjoint τ (σ : Finset V) := fun σ =>
    (hσ _ (Finset.mem_filter.1 σ.2).1).1.symm
  let e : faces L q → faces Δ m := fun σ => ⟨τ ∪ (σ : Finset V), hmem σ⟩
  symm
  refine Fintype.sum_of_injective e ?_ _ _ ?_ ?_
  · intro σ₁ σ₂ h
    have h' : τ ∪ (σ₁ : Finset V) = τ ∪ (σ₂ : Finset V) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← Finset.union_sdiff_cancel_left (hdis σ₁), ← Finset.union_sdiff_cancel_left (hdis σ₂), h']
  · intro s hs
    rw [cone_apply_ev]
    by_cases h1 : τ ⊆ (s : Finset V)
    · rw [ite_eq_left h1]
      by_cases h2 : (s : Finset V) \ τ ∈ faces L q
      · exact absurd ⟨⟨_, h2⟩, Subtype.ext (Finset.union_sdiff_of_subset h1)⟩ hs
      · unfold ev
        rw [dite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, mul_zero]
  · intro σ
    show g (τ ∪ (σ : Finset V)) * c σ = g (τ ∪ (σ : Finset V)) * coneChain L Δ τ q m c (e σ)
    rw [cone_apply_ev, ite_eq_left Finset.subset_union_left]
    show g (τ ∪ (σ : Finset V)) * c σ = g (τ ∪ (σ : Finset V)) * ev L q c ((τ ∪ (σ : Finset V)) \ τ)
    rw [Finset.union_sdiff_cancel_left (hdis σ), ev_self]

/-- a cone evaluated at a face, as a sum over the faces of `L`. -/
theorem cone_eval (L Δ : Finset (Finset V)) (τ : Finset V) (q m : ℤ)
    (hσ : ∀ σ ∈ L, Disjoint σ τ ∧ σ ∪ τ ∈ Δ) (hm : m = q + (τ.card : ℤ)) (c : Chains L q)
    (t : faces Δ m) :
    coneChain L Δ τ q m c t =
      ∑ σ : faces L q, (if τ ∪ (σ : Finset V) = t then (1 : ℤ) else 0) * c σ := by
  have e := cone_sum L Δ τ q m hσ hm (fun s => if s = (t : Finset V) then (1 : ℤ) else 0) c
  rw [← e, Fintype.sum_eq_single t]
  · simp
  · intro s hs
    rw [ite_eq_right (fun h => hs (Subtype.ext h)), zero_mul]

/-- an extension by zero evaluated at a face, as a sum over the faces of `L`. -/
theorem extZero_eval (L Δ : Finset (Finset V)) (q : ℤ) (c : Chains L q) (t : faces Δ q) :
    extZero L Δ q c t = ∑ σ : faces L q, (if (σ : Finset V) = t then (1 : ℤ) else 0) * c σ := by
  rw [extZero_apply_ev]
  unfold ev
  by_cases h : (t : Finset V) ∈ faces L q
  · rw [dite_eq_left h, Fintype.sum_eq_single ⟨t, h⟩]
    · simp
    · intro σ hσ
      rw [ite_eq_right (fun e => hσ (Subtype.ext e)), zero_mul]
  · rw [dite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [ite_eq_right (fun e : (σ : Finset V) = t => h (e ▸ σ.2)), zero_mul]

/-- the transpose of the boundary matrix on a down-closed set of faces. -/
theorem sum_bdM_dual (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (j k : ℤ)
    (hjk : j = k + 1) (σ : faces K j) (h : Finset V → ℤ) :
    ∑ ρ : faces K k, h (ρ : Finset V) * bdM (σ : Finset V) (ρ : Finset V) =
      ∑ x ∈ (σ : Finset V), sign σ x * h ((σ : Finset V).erase x) := by
  unfold bdM
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmem : (σ : Finset V).erase x ∈ faces K k := by
    have h2 := σ.2
    simp only [faces, Finset.mem_filter] at h2 ⊢
    refine ⟨hK _ h2.1 _ (Finset.erase_subset x _), ?_⟩
    have := Finset.card_erase_add_one hx
    omega
  rw [Fintype.sum_eq_single ⟨_, hmem⟩]
  · simp [mul_comm]
  · intro ρ hρ
    rw [ite_eq_right (fun e => hρ (Subtype.ext e.symm)), mul_zero]

/-- a cone on a boundary, evaluated at a face. -/
theorem cone_bd_eval (L Δ : Finset (Finset V)) (hL : ∀ s ∈ L, ∀ t, t ⊆ s → t ∈ L) (τ : Finset V)
    (j k m : ℤ) (hjk : j = k + 1) (hσ : ∀ σ ∈ L, Disjoint σ τ ∧ σ ∪ τ ∈ Δ)
    (hm : m = k + (τ.card : ℤ)) (a : Chains L j) (t : faces Δ m) :
    coneChain L Δ τ k m (bd L j k a) t =
      ∑ σ : faces L j, (∑ x ∈ (σ : Finset V),
        sign σ x * (if τ ∪ (σ : Finset V).erase x = t then (1 : ℤ) else 0)) * a σ := by
  rw [cone_eval L Δ τ k m hσ hm]
  simp_rw [bd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e := sum_bdM_dual L hL j k hjk σ (fun ρ => if τ ∪ ρ = (t : Finset V) then (1 : ℤ) else 0)
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  ring

/-- the sign of a vertex below every vertex of `σ` is `1`. -/
theorem sign_eq_one_of_lt (σ : Finset V) (w : V) (h : ∀ x ∈ σ, w < x) : sign σ w = 1 := by
  unfold F1.sign
  rw [Finset.filter_false_of_mem (fun x hx => not_lt.2 (h x hx).le), Finset.card_empty, pow_zero]

/-- the boundary coefficients of `[w] * [σ]` with `w` below `σ`. -/
theorem bdM_insert_bot (σ t : Finset V) (w : V) (hw : w ∉ σ) (hlt : ∀ x ∈ σ, w < x) :
    bdM (insert w σ) t = (if σ = t then (1 : ℤ) else 0) -
      ∑ x ∈ σ, sign σ x * (if insert w (σ.erase x) = t then (1 : ℤ) else 0) := by
  unfold bdM
  rw [Finset.sum_insert hw, Finset.erase_insert hw, F1.Chain.sign_insert_self,
    sign_eq_one_of_lt σ w hlt, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.erase_insert_of_ne (hlt x hx).ne, F1.Chain.sign_insert_of_lt σ hw (hlt x hx)]
  split_ifs <;> ring

/-- the boundary coefficients of `[u, v] * [σ]` with `u < v` below `σ`. -/
theorem bdM_insert_two (σ t : Finset V) (u v : V) (huv : u < v) (hu : u ∉ σ) (hv : v ∉ σ)
    (hlt : ∀ x ∈ σ, v < x) :
    bdM (insert u (insert v σ)) t = (if insert v σ = t then (1 : ℤ) else 0) -
      (if insert u σ = t then (1 : ℤ) else 0) +
      ∑ x ∈ σ, sign σ x * (if insert u (insert v (σ.erase x)) = t then (1 : ℤ) else 0) := by
  have hu' : u ∉ insert v σ := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact huv.ne h
    · exact hu h
  have hult : ∀ x ∈ σ, u < x := fun x hx => huv.trans (hlt x hx)
  have hS : (∑ x ∈ σ, if (insert u (insert v σ)).erase x = t then sign (insert u (insert v σ)) x
      else 0) = ∑ x ∈ σ, sign σ x * (if insert u (insert v (σ.erase x)) = t then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.erase_insert_of_ne (hult x hx).ne, Finset.erase_insert_of_ne (hlt x hx).ne,
      F1.Chain.sign_insert_of_lt (insert v σ) hu' (hult x hx),
      F1.Chain.sign_insert_of_lt σ hv (hlt x hx)]
    split_ifs <;> ring
  have hU : sign (insert u (insert v σ)) u = 1 := by
    rw [F1.Chain.sign_insert_self, F1.Chain.sign_insert_of_not_lt σ (not_lt.2 huv.le),
      sign_eq_one_of_lt σ u hult]
  have hV : sign (insert u (insert v σ)) v = -1 := by
    rw [F1.Chain.sign_insert_of_lt (insert v σ) hu' huv, F1.Chain.sign_insert_self,
      sign_eq_one_of_lt σ v hlt]
  unfold bdM
  rw [Finset.sum_insert hu', Finset.sum_insert hv, hS, hU, hV, Finset.erase_insert hu',
    Finset.erase_insert_of_ne huv.ne, Finset.erase_insert hv]
  split_ifs <;> ring

/-- (suggested): the Leibniz rule for the cone on one cap `w` (below every non-cap). -/
theorem bd_cone_single (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hord : ∀ c ∈ C, ∀ x : V, x ∉ C → c < x) (w : V) (hw : w ∈ C) (k : ℤ)
    (a : Chains (capLink Δ C {w}) (k + 1)) :
    bd Δ (k + 2) (k + 1) (coneChain (capLink Δ C {w}) Δ {w} (k + 1) (k + 2) a) =
      extZero (capLink Δ C {w}) Δ (k + 1) a -
        coneChain (capLink Δ C {w}) Δ {w} k (k + 1) (bd (capLink Δ C {w}) (k + 1) k a) := by
  have hσ : ∀ σ ∈ capLink Δ C {w}, Disjoint σ {w} ∧ σ ∪ {w} ∈ Δ := fun σ h => (mem_capLink.1 h).1.2
  have hc1 : ((({w} : Finset V).card : ℕ) : ℤ) = 1 := by
    rw [Finset.card_singleton]
    rfl
  funext t
  have e := cone_sum _ Δ {w} (k + 1) (k + 2) hσ (by rw [hc1]; ring) (fun s => bdM s t) a
  rw [Pi.sub_apply, bd_apply, e, extZero_eval,
    cone_bd_eval _ Δ (capLink_down Δ C {w} hΔ) {w} (k + 1) k (k + 1) rfl hσ (by rw [hc1]) a,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hσL : (σ : Finset V) ∈ capLink Δ C {w} := (Finset.mem_filter.1 σ.2).1
  obtain ⟨⟨_, hdw, _⟩, hdC⟩ := mem_capLink.1 hσL
  have hwσ : w ∉ (σ : Finset V) := fun h =>
    Finset.disjoint_left.1 hdw h (Finset.mem_singleton_self w)
  have hlt : ∀ x ∈ (σ : Finset V), w < x := fun x hx =>
    hord w hw x (Finset.disjoint_left.1 hdC hx)
  rw [← sub_mul]
  congr 1
  simp only [← Finset.insert_eq]
  exact bdM_insert_bot σ t w hwσ hlt

/-- (suggested): the Leibniz rule for the cone on a cap edge `u < v` (both below every non-cap). -/
theorem bd_cone_pair (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hord : ∀ c ∈ C, ∀ x : V, x ∉ C → c < x) (u v : V) (hu : u ∈ C) (hv : v ∈ C) (huv : u < v) (q : ℤ)
    (z : Chains (capLink Δ C {u, v}) q) :
    bd Δ (q + 2) (q + 1) (coneChain (capLink Δ C {u, v}) Δ {u, v} q (q + 2) z) =
      coneChain (capLink Δ C {u, v}) Δ {v} q (q + 1) z - coneChain (capLink Δ C {u, v}) Δ {u} q (q + 1) z +
        coneChain (capLink Δ C {u, v}) Δ {u, v} (q - 1) (q + 1) (bd (capLink Δ C {u, v}) q (q - 1) z) := by
  have hcard : ((({u, v} : Finset V).card : ℕ) : ℤ) = 2 := by
    rw [Finset.card_pair huv.ne]
    rfl
  have hc1 : ∀ x : V, ((({x} : Finset V).card : ℕ) : ℤ) = 1 := fun x => by
    rw [Finset.card_singleton]
    rfl
  have hσ : ∀ σ ∈ capLink Δ C {u, v}, Disjoint σ {u, v} ∧ σ ∪ {u, v} ∈ Δ := fun σ h =>
    (mem_capLink.1 h).1.2
  have hσx : ∀ x ∈ ({u, v} : Finset V), ∀ σ ∈ capLink Δ C {u, v}, Disjoint σ {x} ∧ σ ∪ {x} ∈ Δ := by
    intro x hx σ h
    obtain ⟨hd, hun⟩ := hσ σ h
    have hsx : ({x} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.2 hx
    exact ⟨hd.mono_right hsx, hΔ.2 _ hun _ (Finset.union_subset_union (le_refl σ) hsx)⟩
  have hσv := hσx v (by simp)
  have hσu := hσx u (by simp)
  funext t
  have e := cone_sum _ Δ {u, v} q (q + 2) hσ (by rw [hcard]) (fun s => bdM s t) z
  rw [Pi.add_apply, Pi.sub_apply, bd_apply, e,
    cone_eval _ Δ {v} q (q + 1) hσv (by rw [hc1]) z, cone_eval _ Δ {u} q (q + 1) hσu (by rw [hc1]) z,
    cone_bd_eval _ Δ (capLink_down Δ C {u, v} hΔ) {u, v} q (q - 1) (q + 1) (by ring) hσ
      (by rw [hcard]; ring) z,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hσL : (σ : Finset V) ∈ capLink Δ C {u, v} := (Finset.mem_filter.1 σ.2).1
  obtain ⟨⟨_, hd, _⟩, hdC⟩ := mem_capLink.1 hσL
  have huσ : u ∉ (σ : Finset V) := fun h => Finset.disjoint_left.1 hd h (by simp)
  have hvσ : v ∉ (σ : Finset V) := fun h => Finset.disjoint_left.1 hd h (by simp)
  have hlt : ∀ x ∈ (σ : Finset V), v < x := fun x hx =>
    hord v hv x (Finset.disjoint_left.1 hdC hx)
  rw [← sub_mul, ← add_mul]
  congr 1
  simp only [Finset.insert_union, ← Finset.insert_eq]
  exact bdM_insert_two σ t u v huv huσ hvσ hlt

theorem two_cap_filling' (hBB : BdBdProp V) (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hord : ∀ c ∈ C, ∀ x : V, x ∉ C → c < x) (u v : V) (hu : u ∈ C) (hv : v ∈ C) (huv : u < v)
    (q : ℤ) (z : Chains (capLink Δ C {u, v}) q) (au : Chains (capLink Δ C {u}) (q + 1))
    (av : Chains (capLink Δ C {v}) (q + 1))
    (hau : bd Δ (q + 1) q (extZero (capLink Δ C {u}) Δ (q + 1) au) =
      extZero (capLink Δ C {u, v}) Δ q z)
    (hav : bd Δ (q + 1) q (extZero (capLink Δ C {v}) Δ (q + 1) av) =
      extZero (capLink Δ C {u, v}) Δ q z) :
    bd Δ (q + 2) (q + 1)
        (coneChain (capLink Δ C {u, v}) Δ {u, v} q (q + 2) z +
          coneChain (capLink Δ C {v}) Δ {v} (q + 1) (q + 2) av -
          coneChain (capLink Δ C {u}) Δ {u} (q + 1) (q + 2) au) =
      extZero (capLink Δ C {v}) Δ (q + 1) av - extZero (capLink Δ C {u}) Δ (q + 1) au := by
  have hdown : ∀ τ : Finset V, ∀ s ∈ capLink Δ C τ, ∀ t, t ⊆ s → t ∈ capLink Δ C τ := fun τ =>
    capLink_down Δ C τ hΔ
  have hsub : ∀ τ : Finset V, capLink Δ C τ ⊆ Δ := fun _ => capLink_sub
  -- `∂z = 0`, so the cone on `∂z` vanishes
  have h1 : coneChain (capLink Δ C {u, v}) Δ {u, v} (q - 1) (q + 1)
      (bd (capLink Δ C {u, v}) q (q - 1) z) = 0 := by
    have e : extZero (capLink Δ C {u, v}) Δ (q - 1) (bd (capLink Δ C {u, v}) q (q - 1) z) =
        extZero (capLink Δ C {u, v}) Δ (q - 1) 0 := by
      rw [map_zero, ← bd_extZero (hdown _) (hsub _), ← hau, hBB Δ hΔ.2]
    rw [coneChain_congr Δ _ _ (hsub _) (hsub _) {u, v} (q - 1) (q + 1) _ _ e, map_zero]
  -- `[v] ∂a_v = [v] z` and `[u] ∂a_u = [u] z`
  have h2v : coneChain (capLink Δ C {v}) Δ {v} q (q + 1) (bd (capLink Δ C {v}) (q + 1) q av) =
      coneChain (capLink Δ C {u, v}) Δ {v} q (q + 1) z :=
    coneChain_congr Δ _ _ (hsub _) (hsub _) {v} q (q + 1) _ _
      (by rw [← bd_extZero (hdown _) (hsub _), hav])
  have h2u : coneChain (capLink Δ C {u}) Δ {u} q (q + 1) (bd (capLink Δ C {u}) (q + 1) q au) =
      coneChain (capLink Δ C {u, v}) Δ {u} q (q + 1) z :=
    coneChain_congr Δ _ _ (hsub _) (hsub _) {u} q (q + 1) _ _
      (by rw [← bd_extZero (hdown _) (hsub _), hau])
  rw [map_sub, map_add, bd_cone_pair Δ C hΔ hord u v hu hv huv q z, bd_cone_single Δ C hΔ hord v hv q av,
    bd_cone_single Δ C hΔ hord u hu q au, h1, h2v, h2u]
  abel

end F6.Cert
