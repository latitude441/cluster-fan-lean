/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C82

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The number of monomials `x^a` of degree `d` on the vertices of `Δ` whose support is a face of `Δ`. -/
noncomputable def monCount {V : Type} (Δ : Finset (Finset V)) (d : ℕ) : ℕ :=
  Set.ncard {a : V → ℕ | ∃ s ∈ Δ, (∀ v, a v ≠ 0 ↔ v ∈ s) ∧ ∑ v ∈ s, a v = d}

/-- The number of those monomials fixed by the vertex map `φ` (exponent constant along `φ` on the support). -/
noncomputable def fixMonCount {V : Type} (Δ : Finset (Finset V)) (φ : V → V) (d : ℕ) : ℕ :=
  Set.ncard {a : V → ℕ | ∃ s ∈ Δ, (∀ v, a v ≠ 0 ↔ v ∈ s) ∧ ∑ v ∈ s, a v = d ∧ ∀ v ∈ s, a (φ v) = a v}

/-- `t^k / (1 - t^k)` as the power series `∑_{n ≥ 1, k ∣ n} t^n`. -/
noncomputable def geomTail (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if 0 < n ∧ k ∣ n then 1 else 0

/-- The face polynomial `P_(F, w)(x, y)` of `K(F, w)`: `x = X 0` (atoms of one vertex), `y = X 1` (of two). -/
noncomputable def facePoly [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ s ∈ Kfw cs χ F w, MvPolynomial.X 0 ^ (s.filter fun A => A.val.card = 1).card *
    MvPolynomial.X 1 ^ (s.filter fun A => A.val.card = 2).card

/-- Corollary 8.2 (night), both maps. -/
def C82 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
      PowerSeries.mk (fun d => (fixMonCount (cpf cs χ) (Tmap χ F w) d : ℤ)) =
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then geomTail 1 else geomTail 2) (facePoly cs χ F w) ∧
      PowerSeries.mk (fun d => (monCount (Kfw cs χ F w) d : ℤ)) =
          MvPolynomial.aeval (fun _ : Fin 2 => geomTail 1) (facePoly cs χ F w)

def UNIT_P5C82 : Prop := C82

end P5C82

namespace HXP5C82Aux

open P5C82 F16 Classical

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder

private noncomputable def onFace {V : Type} (φ : V → V) (d : ℕ) (σ : Finset V) :
    Finset (V → ℕ) :=
  (σ.piAntidiag d).filter fun a => ∀ v ∈ σ, a v ≠ 0 ∧ a (φ v) = a v

private theorem mem_onFace {V : Type} {φ : V → V} {d : ℕ} {σ : Finset V} {a : V → ℕ} :
    a ∈ onFace φ d σ ↔ (∀ v, a v ≠ 0 ↔ v ∈ σ) ∧
      (∑ v ∈ σ, a v) = d ∧ ∀ v ∈ σ, a (φ v) = a v := by
  classical
  rw [onFace, Finset.mem_filter, Finset.mem_piAntidiag]
  exact ⟨fun ⟨⟨hd, hsub⟩, h⟩ =>
    ⟨fun v => ⟨hsub v, fun hv => (h v hv).1⟩, hd, fun v hv => (h v hv).2⟩,
    fun ⟨hs, hd, hf⟩ => ⟨⟨hd, fun v => (hs v).1⟩, fun v hv => ⟨(hs v).2 hv, hf v hv⟩⟩⟩

/-- Enumerate fixed monomials by their unique support in an indexed family of faces. -/
private theorem count_supports {V I : Type} (D : Finset (Finset V)) (φ : V → V) (d : ℕ)
    (G : Finset I) (u : I → Finset V) (hu : Set.InjOn u (G : Set I))
    (hin : ∀ i ∈ G, u i ∈ D)
    (hcover : ∀ σ ∈ D, (∀ v ∈ σ, φ v ∈ σ) → ∃ i ∈ G, u i = σ) :
    fixMonCount D φ d = ∑ i ∈ G, (onFace φ d (u i)).card := by
  classical
  let E := G.biUnion fun i => onFace φ d (u i)
  have he : {a : V → ℕ | ∃ σ ∈ D, (∀ v, a v ≠ 0 ↔ v ∈ σ) ∧
      ∑ v ∈ σ, a v = d ∧ ∀ v ∈ σ, a (φ v) = a v} = (E : Set (V → ℕ)) := by
    ext a
    change _ ↔ a ∈ G.biUnion _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨σ, hσ, hs, hd, hf⟩
      obtain ⟨i, hi, rfl⟩ := hcover σ hσ (fun v hv =>
        (hs _).1 ((hf v hv).symm ▸ (hs v).2 hv))
      exact ⟨i, hi, mem_onFace.mpr ⟨hs, hd, hf⟩⟩
    · rintro ⟨i, hi, hai⟩
      exact ⟨u i, hin i hi, mem_onFace.mp hai⟩
  rw [fixMonCount, he, Set.ncard_coe_finset]
  apply Finset.card_biUnion
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro a hai haj
  exact hij (hu hi hj (Finset.ext fun v =>
    ((mem_onFace.mp hai).1 v).symm.trans ((mem_onFace.mp haj).1 v)))

/-- On a partitioned face, each block contributes an arbitrary positive multiple of its size. -/
private theorem card_on_blocks {V I : Type} (φ : V → V) (d : ℕ) (σ : Finset V)
    (s : Finset I) (block : I → Finset V) (q : V → I)
    (hq : ∀ v, q v ∈ s ↔ v ∈ σ)
    (hb : ∀ i ∈ s, ∀ v, q v = i ↔ v ∈ block i)
    (hne : ∀ i ∈ s, (block i).Nonempty)
    (hfixed : ∀ a : V → ℕ, (∀ v ∈ σ, a (φ v) = a v) ↔
      ∀ i ∈ s, ∀ v ∈ block i, ∀ z ∈ block i, a z = a v) :
    ((onFace φ d σ).card : ℤ) =
      PowerSeries.coeff d (∏ i ∈ s, geomTail (block i).card) := by
  classical
  let codes := (Finset.finsuppAntidiag s d).filter
    (fun w => ∀ i ∈ s, 0 < w i ∧ (block i).card ∣ w i)
  have mem_codes (w : I →₀ ℕ) : w ∈ codes ↔ (∑ i ∈ s, w i) = d ∧ w.support ⊆ s ∧
      ∀ i ∈ s, 0 < w i ∧ (block i).card ∣ w i := by
    simp only [codes, Finset.mem_filter, Finset.mem_finsuppAntidiag, and_assoc]
  let encode (a : V → ℕ) : I →₀ ℕ := Finsupp.onFinset s
    (fun i => if i ∈ s then ∑ v ∈ block i, a v else 0)
    (fun i hi => by by_contra hn; simp [hn] at hi)
  let decode (w : I →₀ ℕ) (v : V) := w (q v) / (block (q v)).card
  have enc (a : V → ℕ) (i : I) :
      encode a i = if i ∈ s then ∑ v ∈ block i, a v else 0 := rfl
  have sum_blocks (a : V → ℕ) : ∑ i ∈ s, ∑ v ∈ block i, a v = ∑ v ∈ σ, a v := by
    calc
      _ = ∑ i ∈ s, ∑ v ∈ σ.filter (fun v => q v = i), a v := by
        apply Finset.sum_congr rfl
        intro i hi
        have eq_fiber : σ.filter (fun v => q v = i) = block i := by
          ext v
          rw [Finset.mem_filter, ← hb i hi v]
          exact ⟨And.right, fun hv => ⟨(hq v).1 (hv ▸ hi), hv⟩⟩
        rw [eq_fiber]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun v hv => (hq v).2 hv) a
  have sum_fixed {a : V → ℕ} (hf : ∀ v ∈ σ, a (φ v) = a v)
      {i : I} (hi : i ∈ s) {v : V} (hv : v ∈ block i) :
      ∑ z ∈ block i, a z = (block i).card * a v := by
    calc
      _ = ∑ _z ∈ block i, a v := Finset.sum_congr rfl ((hfixed a).1 hf i hi v hv)
      _ = _ := by simp
  have off (w : I →₀ ℕ) (hw : w ∈ codes) {i : I} (hi : i ∉ s) : w i = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => hi (((mem_codes w).1 hw).2.1 h))
  have dec_sum (w : I →₀ ℕ) {i : I} (hi : i ∈ s) (hdvd : (block i).card ∣ w i) :
      ∑ v ∈ block i, decode w v = w i := by
    calc
      _ = ∑ _v ∈ block i, w i / (block i).card := Finset.sum_congr rfl fun v hv => by
        simp only [decode, (hb i hi v).2 hv]
      _ = (block i).card * (w i / (block i).card) := by simp
      _ = w i := Nat.mul_div_cancel_left' hdvd
  have dec_support (w : I →₀ ℕ) (hw : w ∈ codes) (v : V) : decode w v ≠ 0 ↔ v ∈ σ := by
    by_cases hv : v ∈ σ
    · obtain ⟨hp, hdvd⟩ := ((mem_codes w).1 hw).2.2 _ ((hq v).2 hv)
      refine iff_of_true ?_ hv
      intro hz
      have he := Nat.mul_div_cancel_left' hdvd
      change w (q v) / (block (q v)).card = 0 at hz
      rw [hz, Nat.mul_zero] at he
      exact hp.ne' he.symm
    · simp [decode, off w hw (mt (hq v).1 hv), hv]
  have bij : (onFace φ d σ).card = codes.card := by
    apply Finset.card_nbij' encode decode
    · intro a ha
      obtain ⟨hs, hd, hf⟩ := mem_onFace.mp ha
      apply (mem_codes _).2
      refine ⟨?_, ?_, ?_⟩
      · calc
          (∑ i ∈ s, encode a i) = ∑ i ∈ s, ∑ v ∈ block i, a v :=
            Finset.sum_congr rfl fun i hi => by rw [enc, ite_eq_left hi]
          _ = d := (sum_blocks a).trans hd
      · intro i hi
        by_contra hn
        exact (Finsupp.mem_support_iff.mp hi) (by rw [enc, ite_eq_right hn])
      · intro i hi
        obtain ⟨v, hv⟩ := hne i hi
        have hqv := (hb i hi v).2 hv
        have hvσ := (hq v).1 (hqv ▸ hi)
        rw [enc, ite_eq_left hi, sum_fixed hf hi hv]
        exact ⟨Nat.mul_pos (Finset.card_pos.mpr (hne i hi))
          (Nat.pos_of_ne_zero ((hs v).2 hvσ)), ⟨a v, rfl⟩⟩
    · intro w hw
      apply mem_onFace.mpr
      refine ⟨dec_support w hw, ?_, (hfixed _).2 ?_⟩
      · calc
          _ = ∑ i ∈ s, ∑ v ∈ block i, decode w v := (sum_blocks _).symm
          _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi =>
            dec_sum w hi (((mem_codes w).1 hw).2.2 _ hi).2
          _ = d := ((mem_codes w).1 hw).1
      · intro i hi v hv z hz
        simp only [decode, (hb i hi v).2 hv, (hb i hi z).2 hz]
    · intro a ha
      obtain ⟨hs, _, hf⟩ := mem_onFace.mp ha
      funext v
      change encode a (q v) / (block (q v)).card = a v
      by_cases hv : v ∈ σ
      · have hi := (hq v).2 hv
        rw [enc, ite_eq_left hi, sum_fixed hf hi ((hb _ hi v).1 rfl)]
        exact Nat.mul_div_cancel_left _ (Finset.card_pos.mpr (hne _ hi))
      · have hz : a v = 0 := by by_contra hn; exact hv ((hs v).1 hn)
        rw [enc, ite_eq_right (mt (hq v).1 hv), Nat.zero_div, hz]
    · intro w hw
      apply Finsupp.ext
      intro i
      rw [enc]
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]
        exact dec_sum w hi (((mem_codes w).1 hw).2.2 i hi).2
      · rw [ite_eq_right hi]
        exact (off w hw hi).symm
  rw [bij, PowerSeries.coeff_prod]
  simp only [codes, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro w _
  simp only [geomTail, PowerSeries.coeff_mk, Finset.prod_boole]

/-- Positive exponents on an ordinary face have one independent geometric factor per vertex. -/
private theorem mon_series {V : Type} (D : Finset (Finset V)) :
    PowerSeries.mk (fun d => (monCount D d : ℤ)) =
      ∑ s ∈ D, geomTail 1 ^ s.card := by
  classical
  apply PowerSeries.ext
  intro d
  have hc : monCount D d = fixMonCount D id d := by simp [monCount, fixMonCount]
  rw [PowerSeries.coeff_mk, hc, count_supports D id d D id (fun _ _ _ _ h => h)
    (fun _ h => h) (fun σ h _ => ⟨σ, h, rfl⟩), Nat.cast_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h := card_on_blocks id d s s (fun i => {i}) id (fun _ => Iff.rfl)
    (fun i _ v => by simp) (fun i _ => Finset.singleton_nonempty i)
    (fun a => by simp)
  simpa using h

private theorem prod_sizes {I R : Type} [CommMonoid R] (s : Finset I) (k : I → ℕ)
    (hk : ∀ i ∈ s, k i = 1 ∨ k i = 2) (g : ℕ → R) :
    (∏ i ∈ s, g (k i)) =
      g 1 ^ (s.filter fun i => k i = 1).card * g 2 ^ (s.filter fun i => k i = 2).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hr := ih (fun j hj => hk j (Finset.mem_insert_of_mem hj))
    rcases hk i (Finset.mem_insert_self ..) with h | h <;>
      simp [hi, h, Finset.filter_insert, hr, pow_succ, mul_assoc, mul_left_comm, mul_comm]

section Reflections

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
  {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (w : W)

/-- On a forward-invariant face two steps restore the label, which identifies the vertex. -/
private theorem square_on_face {σ : Finset (CPFVtx B)} (hσ : σ ∈ cpf cs χ)
    (hmap : ∀ v ∈ σ, Tmap χ F w v ∈ σ) {v : CPFVtx B} (hv : v ∈ σ) :
    Tmap χ F w (Tmap χ F w v) = v := by
  have hr := ((F44.Vert.mem_verts_cpf cs χ v).mp
    (F44.Vert.mem_verts_of_mem_face cs χ hσ hv)).1
  apply cpf_root_injOn cs χ σ hσ _ (hmap _ (hmap v hv)) _ hv
  cases F with
  | S => exact F44.Bridge.sphi_sphi cs χ hr
  | SR => exact F44.Bridge.srphi_srphi cs χ hr

/-- An atom containing a vertex is exactly that vertex together with its image. -/
private theorem face_atom {s : Finset (AtomOf (CPFVtx B))} (hs : s ∈ Kfw cs χ F w)
    {A : AtomOf (CPFVtx B)} (hA : A ∈ s) :
    A.val.Nonempty ∧ ∀ v ∈ A.val, ({v, Tmap χ F w v} : Finset _) = A.val := by
  classical
  let f := Tmap χ F w
  have ha : A.val ∈ atoms (cpf cs χ) f := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ((OrbitApi.mem_orbitC_iff.mp hs).1 hA)
    exact ha
  obtain ⟨hy, hn, hi, hm⟩ := OrbitApi.mem_atoms_iff.mp ha
  refine ⟨hn, ?_⟩
  intro v hv
  have hmap : ∀ z ∈ A.val, f z ∈ A.val := fun _ hz => OrbitApi.mem_of_image_eq hi hz
  have hff : f (f v) = v := square_on_face χ F w hy hmap hv
  have hsub : ({v, f v} : Finset _) ⊆ A.val := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hv
    · exact Finset.mem_singleton.mp hz ▸ hmap v hv
  exact hm _ ((cpf_isComplex cs χ).2 _ hy _ hsub) hsub (by simp)
    (by
      change ({v, f v} : Finset _).image f = {v, f v}
      simp [hff, Finset.pair_comm])

private theorem coeff_orbit_face (d : ℕ) {s : Finset (AtomOf (CPFVtx B))}
    (hs : s ∈ Kfw cs χ F w) :
    ((onFace (Tmap χ F w) d (s.biUnion AtomOf.val)).card : ℤ) =
      PowerSeries.coeff d (∏ A ∈ s, geomTail A.val.card) := by
  classical
  let f := Tmap χ F w
  let q (v : CPFVtx B) : AtomOf (CPFVtx B) := ⟨{v, f v}⟩
  have hb (A : AtomOf (CPFVtx B)) (hA : A ∈ s) (v : CPFVtx B) :
      q v = A ↔ v ∈ A.val := by
    constructor
    · rintro rfl
      exact Finset.mem_insert_self ..
    · intro hv
      exact congrArg AtomOf.mk ((face_atom χ F w hs hA).2 v hv)
  apply card_on_blocks f d _ s AtomOf.val q _ hb (fun A hA => (face_atom χ F w hs hA).1)
  · intro a
    constructor
    · intro hf A hA v hv z hz
      rw [← (face_atom χ F w hs hA).2 v hv] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rfl
      · rw [Finset.mem_singleton.mp hz]
        exact hf v (Finset.mem_biUnion.mpr ⟨A, hA, hv⟩)
    · intro h v hv
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
      apply h A hA v hvA
      rw [← (face_atom χ F w hs hA).2 v hvA]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro v
    constructor
    · intro hv
      exact Finset.mem_biUnion.mpr ⟨q v, hv, (hb _ hv v).1 rfl⟩
    · intro hv
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
      rw [(hb A hA v).2 hvA]
      exact hA

private theorem trace_series :
    PowerSeries.mk (fun d => (fixMonCount (cpf cs χ) (Tmap χ F w) d : ℤ)) =
      ∑ s ∈ Kfw cs χ F w, ∏ A ∈ s, geomTail A.val.card := by
  classical
  let f := Tmap χ F w
  let u := fun s : Finset (AtomOf (CPFVtx B)) => s.biUnion AtomOf.val
  let K := orbitC (cpf cs χ) f
  obtain ⟨himage, hinj⟩ := OrbitApi.orbitC_faces (cpf cs χ) f (cpf_isComplex cs χ)
  have hin : ∀ s ∈ K, u s ∈ cpf cs χ := fun s hs =>
    (OrbitApi.mem_orbitC_iff.mp hs).2
  have hcover (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ) (hmap : ∀ v ∈ σ, f v ∈ σ) :
      ∃ s ∈ K, u s = σ := by
    have hinv : σ.image f = σ := by
      ext v
      constructor
      · rintro hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        exact hmap z hz
      · intro hv
        exact Finset.mem_image.mpr ⟨f v, hmap v hv, square_on_face χ F w hσ hmap hv⟩
    have hm := (Finset.ext_iff.mp himage σ).2 (Finset.mem_filter.mpr ⟨hσ, hinv⟩)
    exact Finset.mem_image.mp hm
  apply PowerSeries.ext
  intro d
  change PowerSeries.coeff d (PowerSeries.mk (fun n => (fixMonCount (cpf cs χ) f n : ℤ))) =
    PowerSeries.coeff d (∑ s ∈ K, ∏ A ∈ s, geomTail A.val.card)
  rw [PowerSeries.coeff_mk, count_supports _ f d K u hinj hin hcover, Nat.cast_sum, map_sum]
  exact Finset.sum_congr rfl fun s hs => coeff_orbit_face χ F w d hs

private theorem eval_products (g : ℕ → PowerSeries ℤ) (p : Fin 2 → PowerSeries ℤ)
    (h0 : p 0 = g 1) (h1 : p 1 = g 2) :
    (∑ s ∈ Kfw cs χ F w, ∏ A ∈ s, g A.val.card) =
      MvPolynomial.aeval p (facePoly cs χ F w) := by
  classical
  simp only [facePoly, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, h0, h1]
  apply Finset.sum_congr rfl
  intro s hs
  apply prod_sizes
  intro A hA
  obtain ⟨hn, hp⟩ := face_atom χ F w hs hA
  obtain ⟨v, hv⟩ := hn
  rw [← hp v hv]
  by_cases h : Tmap χ F w v = v
  · simp [h]
  · simp [Ne.symm h]

end Reflections

end HXP5C82Aux

theorem P5C82.unitProof_P5C82 : P5C82.UNIT_P5C82 := by
  classical
  intro B W _ _ M _ _ cs _ χ F w
  constructor
  · exact (HXP5C82Aux.trace_series χ F w).trans
      (HXP5C82Aux.eval_products χ F w P5C82.geomTail _ (by simp) (by simp))
  · refine (HXP5C82Aux.mon_series _).trans ?_
    simpa only [Finset.prod_const] using
      (HXP5C82Aux.eval_products χ F w (fun _ => P5C82.geomTail 1) (fun _ => P5C82.geomTail 1)
        rfl rfl)
