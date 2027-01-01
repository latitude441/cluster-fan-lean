/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3fl
public import Library.Base049.ParaApi
public import Library.Base057.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3LK

open F1 F16 L84F P3RL
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- **Lemma 9.11 (the link of an atom over negative simple roots).** `l` lists the `τ`-orbit `O` of nodes. The group `W'` is given by a Coxeter system `cs'` whose nodes are
the nodes of `W` outside `O` (embedded by `e`), with the inherited Coxeter matrix. `c'` is the word `c` without the letters of `O`, and `τ'` is the restriction of `τ`. -/
def UNIT_P3LK : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), IsCoxWord c →
    ∀ τ : Equiv.Perm B, (∀ i j, M (τ i) (τ j) = M i j) → cs.wordProd (c.map τ) = cs.wordProd c →
    ∀ (w : W) (D : Set (B →₀ ℝ)), (∀ a ∈ D, IsLabel cs a) → MSTHM2.tw τ '' D = D →
    ∀ l : List B, P3FL.IsNodeOrbit τ l →
    ∀ q : AtomOf (CPFVtx B), {q} ∈ orbitC (cpfD cs c D) (MSTHM2.Th cs τ w) → {a | ∃ v ∈ q.val, v.root = a} = {a | ∃ i ∈ l, a = -simpleRoot i} →
      (∃ cs' : CoxeterSystem (F13.restrictMatrix M {j | j ∉ l}) (F16.parabolic cs {j | j ∉ l}), ∀ i, (cs'.simple i : W) = cs.simple (i : B)) ∧
      ∀ (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (e : B' → B),
        Function.Injective e → (∀ j, j ∉ l ↔ ∃ k, e k = j) → (∀ k m, M' k m = M (e k) (e m)) →
        ∀ c' : List B', c'.map e = c.filter (fun j => decide (j ∉ l)) → ∀ τ' : Equiv.Perm B', (∀ k, e (τ' k) = τ (e k)) →
          (∃ φ : W' →* W, Function.Injective φ ∧ (∀ k, φ (cs'.simple k) = cs.simple (e k)) ∧ φ.range = F16.parabolic cs {j | j ∉ l}) ∧
          IsCoxWord c' ∧ (∀ k m, M' (τ' k) (τ' m) = M' k m) ∧ cs'.wordProd (c'.map τ') = cs'.wordProd c' ∧
          ∃ w' : W', SimpIso (link (orbitC (cpfD cs c D) (MSTHM2.Th cs τ w)) {q})
              (orbitC (cpfD cs' c' {a | Finsupp.mapDomain e a ∈ D}) (MSTHM2.Th cs' τ' w')) ∧
            Module.finrank ℝ (LinearMap.ker (MSTHM2.Wt cs' τ' w' - 1)) + 1 = Module.finrank ℝ (LinearMap.ker (MSTHM2.Wt cs τ w - 1))

section Descent

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a positive root of `W` supported in the nodes of `W'` is `e_*` of a positive root of `W'`. -/
theorem descent [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (e : B' → B) (he : Function.Injective e)
    (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∀ b ∈ positiveRoots cs, (∀ i, (∀ k', e k' ≠ i) → b i = 0) → ∃ b' ∈ positiveRoots cs', Finsupp.mapDomain e b' = b := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨b0, hb0, hb0i, hb0n⟩ := hcon
  let Bad : Set (B →₀ ℝ) :=
    {b | b ∈ positiveRoots cs ∧ (∀ i, (∀ k', e k' ≠ i) → b i = 0) ∧ ∀ b' ∈ positiveRoots cs', Finsupp.mapDomain e b' ≠ b}
  have hne : Bad.Nonempty := ⟨b0, hb0, hb0i, hb0n⟩
  have hpf : (positiveRoots cs).Finite := F26.Glue.positiveRoots_finite cs
  have hfin : Bad.Finite := hpf.subset (fun x hx => hx.1)
  obtain ⟨b, ⟨hb, hbi, hbn⟩, hmin⟩ := Set.exists_min_image Bad (fun x => ∑ m, x m) hfin hne
  have hns : ∀ k, b ≠ simpleRoot k := by
    intro k hk
    obtain ⟨k', hk'⟩ : ∃ k', e k' = k := by
      by_contra hh
      have := hbi k fun k' hk' => hh ⟨k', hk'⟩
      rw [hk] at this
      simp [F16.Glue.simpleRoot_apply_self] at this
    refine hbn (simpleRoot k') (F26.Glue.simpleRoot_mem_positiveRoots cs' k') ?_
    rw [hk, ← hk']
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  have hnn : ∀ m, 0 ≤ b m := hb.2
  have hbb : F16.CoxeterMatrix.geometricForm M b b = 1 := by
    obtain ⟨w, j, hwj⟩ := hb.1
    rw [← hwj]
    exact F16.Glue.geometricForm_root_self cs w j
  have hsum : F16.CoxeterMatrix.geometricForm M b b =
      ∑ k ∈ b.support, b k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) b :=
    F26.Glue.form_eq_sum b b
  obtain ⟨k, hksupp, hkpos⟩ : ∃ k ∈ b.support, 0 < b k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := by
    by_contra h
    push_neg at h
    have := Finset.sum_nonpos h
    linarith
  have hbk : 0 < b k := lt_of_le_of_ne (hnn k) (Ne.symm (Finsupp.mem_support_iff.1 hksupp))
  have hBk : 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot k) b := (mul_pos_iff_of_pos_left hbk).1 hkpos
  obtain ⟨k', hk'⟩ : ∃ k', e k' = k := by
    by_contra hh
    have := hbi k fun k' hk' => hh ⟨k', hk'⟩
    linarith
  obtain ⟨hcpos, -⟩ := F26.Glue.simple_apply_mem_positiveRoots cs k hb (hns k)
  have hci : ∀ i, (∀ k', e k' ≠ i) → (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) i = 0 := by
    intro i hi
    have hki : k ≠ i := fun h => hi k' (hk'.trans h)
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    unfold simpleRoot
    rw [hbi i hi, Finsupp.single_apply, if_neg hki]
    simp
  have hlt : ∑ m, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) m < ∑ m, b m := by
    rw [F49.ParaApi.height_simple_apply]
    linarith
  have hcnot : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b) ∉ Bad := by
    intro hcB
    have := hmin _ hcB
    linarith
  have hex : ∃ β ∈ positiveRoots cs', Finsupp.mapDomain e β =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) b := by
    by_contra hh
    push_neg at hh
    exact hcnot ⟨hcpos, hci, hh⟩
  obtain ⟨β, hβ, hβc⟩ := hex
  have hb'b : Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k') β) = b := by
    have h1 := F49.BaseApi.transport_simple cs cs' e hM k' β
    rw [hk', hβc] at h1
    rw [← h1, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
      F16.Glue.geometricRepresentation_one_apply]
  refine hbn _ ⟨F16.Glue.geometricRepresentation_mem_roots cs' _ hβ.1, fun m => ?_⟩ hb'b
  have := Finsupp.mapDomain_apply_of_injective he (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k') β) m
  rw [hb'b] at this
  rw [← this]
  exact hnn (e m)

end Descent

section Gen

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem rel_iso {X : Finset (Finset V)} {X' : Finset (Finset V')} (hX : IsComplex X) (h : MSL.Rel X X') : SimpIso X X' := by
  obtain ⟨φ, hi, rfl⟩ := h
  have hv : ∀ v, v ∈ verts X ↔ {v} ∈ X := fun v => F18.JoinApi.mem_verts_iff X v
  have hin : ∀ F ∈ X, ∀ v ∈ F, v ∈ (↑(X.biUnion id) : Set V) := fun F hF v hv => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨F, hF, hv⟩)
  have hvin : ∀ v ∈ verts X, v ∈ (↑(X.biUnion id) : Set V) := fun v h => hin _ ((hv v).1 h) v (Finset.mem_singleton_self v)
  have hX' : IsComplex (X.image (Finset.image φ)) := by
    refine ⟨Finset.mem_image.2 ⟨∅, hX.1, Finset.image_empty _⟩, fun s hs t ht => ?_⟩
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hs
    refine Finset.mem_image.2 ⟨F.filter fun v => φ v ∈ t, hX.2 F hF _ (Finset.filter_subset _ _), ?_⟩
    ext y
    constructor
    · intro h; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_filter.1 hv).2
    · intro h; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (ht h); exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, h⟩)
  have hv' : ∀ v, v ∈ verts (X.image (Finset.image φ)) ↔ {v} ∈ X.image (Finset.image φ) := fun v => F18.JoinApi.mem_verts_iff _ v
  refine F18.JoinApi.simpIso_of_bijOn X _ (F18.JoinApi.face_subset_verts_aux X hX) (F18.JoinApi.face_subset_verts_aux _ hX') φ ?_ ?_ ?_ ?_
  · intro v h; rw [hv'] ; exact Finset.mem_image.2 ⟨{v}, (hv v).1 h, Finset.image_singleton _ _⟩
  · intro v h v' h' e; exact hi (hvin v h) (hvin v' h') e
  · intro y hy
    obtain ⟨F, hF, h2⟩ := Finset.mem_image.1 ((hv' y).1 hy)
    obtain ⟨v, h3, h4⟩ := Finset.mem_image.1 (h2 ▸ Finset.mem_singleton_self y)
    exact ⟨v, (hv v).2 (hX.2 F hF _ (Finset.singleton_subset_iff.2 h3)), h4⟩
  · intro s hs
    refine ⟨fun h => Finset.mem_image_of_mem _ h, fun h => ?_⟩
    obtain ⟨F, hF, h2⟩ := Finset.mem_image.1 h
    have h3 : (F : Set V) = s := (hi.image_eq_image_iff (fun v hv => hin F hF v hv) fun v hv => hvin v (hs hv)).1 (by rw [← Finset.coe_image, h2, Finset.coe_image])
    rw [← Finset.coe_injective h3]; exact hF

theorem link_complex {X : Finset (Finset V)} (hX : IsComplex X) {q : V} (hq : {q} ∈ X) : IsComplex (link X {q}) := by
  refine ⟨Finset.mem_filter.2 ⟨hX.1, Finset.disjoint_empty_left _, by rwa [Finset.empty_union]⟩, fun s hs t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hX.2 s h1 t ht, Finset.disjoint_of_subset_left ht h2, hX.2 _ h3 _ (Finset.union_subset_union_left ht)⟩

end Gen

section Elt

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-- The pairing of the word determines the Coxeter element. -/
theorem prod_of_eu (cs : CoxeterSystem M W) {c d : List B} (hc : IsCoxWord c) (hd : IsCoxWord d) (h : ∀ a j, eu M c a j = eu M d a j) : cs.wordProd c = cs.wordProd d := by
  have key : ∀ x, gr cs (cs.wordProd c.reverse) x = gr cs (cs.wordProd d.reverse) x := by
    intro x
    obtain ⟨a, ha⟩ : ∃ a, a = gr cs (cs.wordProd c.reverse) x - x := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := exists_vec cs fun j => -eu M c a j
    have h1 := inv_word_ray cs c hc.1 a r (fun i hi => absurd (hc.2 i) hi) fun j _ => hr j
    have h2 := inv_word_ray cs d hd.1 a r (fun i hi => absurd (hd.2 i) hi) fun j _ => by rw [← h]; exact hr j
    have h3 : x - r = 0 := fixed_eq_zero cs c hc.1 _ (fun i hi => absurd (hc.2 i) hi) (by rw [map_sub, h1, show gr cs (cs.wordProd c.reverse) x = a + x by rw [ha]; abel]; abel)
    rw [sub_eq_zero.1 h3, h1, h2]
  have h4 := F16.Glue.geometricRepresentation_injective cs (LinearMap.ext key)
  rw [cs.wordProd_reverse, cs.wordProd_reverse] at h4
  exact inv_injective h4

theorem Tm_full (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (τ : Equiv.Perm B) (w : W) : MSL.Tm cs c τ w = MSTHM2.Th cs τ w := by
  funext v; unfold MSL.Tm MSTHM2.Th; rw [pj_full cs hc]; rfl

theorem ker_eq (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (τ : Equiv.Perm B) (w : W) :
    LinearMap.ker (MSTHM2.Wt cs τ w - 1) = F74.fixIn (MSL.Ec M c) (MSL.Al cs c τ w) := by
  have e1 : MSL.Al cs c τ w = MSTHM2.Wt cs τ w := LinearMap.ext fun x => pj_full cs hc _
  have e2 : MSL.Ec M c = ⊤ := by ext x; exact ⟨fun _ => trivial, fun _ j hj => absurd (hc.2 j) hj⟩
  unfold F74.fixIn; rw [e1, e2, top_inf_eq]

omit [Finite W] in
theorem cut_word {c : List B} (hn : c.Nodup) (I : B → Prop) (a : B →₀ ℝ) (ha : ∀ i, I i → a i = 0) (j : B) (hj : ¬ I j) :
    eu M c a j = eu M (c.filter fun i => decide ¬ I i) a j := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    have hn' := List.nodup_cons.1 hn
    by_cases hs : I s
    · rw [eu_cons_of_zero hn'.1 (ha s hs), ih hn'.2, List.filter_cons_of_neg (by simpa using hs)]
    · rw [List.filter_cons_of_pos (by simpa using hs)]
      simp only [eu, ih hn'.2, List.mem_filter, decide_eq_true_eq]
      simp [hj]

end Elt

section Para

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
  {B' W' : Type} [Fintype B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W']

/-- The data of the parabolic subgroup. -/
structure Par (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') (e : B' → B) (φ : W' →* W) : Prop where
  inj : Function.Injective e
  mat : ∀ k m, M' k m = M (e k) (e m)
  sim : ∀ k, φ (cs'.simple k) = cs.simple (e k)

/-- `e_* : V' → V`. -/
noncomputable def E (e : B' → B) : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ e

omit [Fintype B] [Fintype B'] in
theorem E_simple (e : B' → B) (k : B') : E e (simpleRoot k) = simpleRoot (e k) := Finsupp.mapDomain_single

theorem exists_phi (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {e : B' → B} (he : Function.Injective e) (hM : ∀ k m, M' k m = M (e k) (e m)) :
    ∃ φ : W' →* W, Par cs cs' e φ :=
  ⟨cs'.lift ⟨fun k => cs.simple (e k), fun k m => by rw [hM]; exact cs.simple_mul_simple_pow _ _⟩, he, hM, fun k => cs'.lift_apply_simple _ k⟩

variable {cs : CoxeterSystem M W} {cs' : CoxeterSystem M' W'} {e : B' → B} {φ : W' →* W}

theorem Par.gr (h : Par cs cs' e φ) (z : W') : ∀ x, gr cs (φ z) (E e x) = E e (gr cs' z x) := by
  induction z using cs'.simple_induction with
  | simple k => intro x; rw [h.sim]; exact F49.BaseApi.transport_simple cs cs' e h.mat k x
  | one => intro x; rw [map_one, gr_one, gr_one]
  | mul a b ha hb => intro x; rw [map_mul, gr_mul, hb, ha, gr_mul]

omit [Fintype B] [Fintype B'] [Finite W] [Finite W'] in
theorem Par.app (h : Par cs cs' e φ) (x : B' →₀ ℝ) (k : B') : E e x (e k) = x k := Finsupp.mapDomain_apply_of_injective h.inj x k

omit [Fintype B] [Fintype B'] in
theorem E_off (x : B' →₀ ℝ) {i : B} (hi : ¬ ∃ k, e k = i) : E e x i = 0 := Finsupp.mapDomain_of_notMem_range x i fun ⟨k, hk⟩ => hi ⟨k, hk⟩

omit [Fintype B] [Fintype B'] [Finite W] [Finite W'] in
theorem Par.E_inj (h : Par cs cs' e φ) : Function.Injective (E e) := Finsupp.mapDomain_injective h.inj

theorem Par.phi_inj (h : Par cs cs' e φ) : Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun z hz => ?_
  refine F16.Glue.geometricRepresentation_injective cs' (LinearMap.ext fun x => h.E_inj ?_)
  change E e (L84F.gr cs' z x) = E e (L84F.gr cs' 1 x)
  rw [← h.gr, hz, gr_one, gr_one]

theorem Par.cC (h : Par cs cs' e φ) (k m : B') : cC M (e k) (e m) = cC M' k m := by
  unfold L84F.cC crd
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, h.mat]

theorem Par.crd (h : Par cs cs' e φ) (x : B' →₀ ℝ) (k : B') : crd M (E e x) (e k) = crd M' x k := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; unfold L84F.crd; rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, crd_add, crd_add, hf, hg]
  | single m r =>
    have h1 : Finsupp.single m r = r • (simpleRoot m : B' →₀ ℝ) := by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, crd_smul, crd_smul, E_simple]
    exact congrArg (r * ·) (h.cC k m)

theorem Par.eu (h : Par cs cs' e φ) (x : B' →₀ ℝ) (k : B') : ∀ c' : List B', eu M (c'.map e) (E e x) (e k) = eu M' c' x k
  | [] => rfl
  | s :: c' => by
    simp only [List.map_cons, L84F.eu, h.eu x k c', h.cC, h.app, h.inj.eq_iff, List.mem_map_of_injective h.inj]

theorem Par.pr (h : Par cs cs' e φ) (x : B' →₀ ℝ) (y : B → ℝ) : pr (E e x) y = pr x fun k => y (e k) := by
  induction x using Finsupp.induction_linear with
  | zero => unfold L84F.pr; simp
  | add f g hf hg => rw [map_add, pr_add_left, pr_add_left, hf, hg]
  | single m r =>
    have h1 : Finsupp.single m r = r • (simpleRoot m : B' →₀ ℝ) := by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, E_simple]
    have h2 : ∀ {C : Type} [Fintype C] (i : C) (y : C → ℝ), L84F.pr (r • (simpleRoot i : C →₀ ℝ)) y = r * y i := fun i y => by
      rw [← pr_simple i y]; unfold L84F.pr; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    rw [h2, h2]

omit [Finite W] [Finite W'] [Fintype B] [Fintype B'] in
theorem Par.neg_iff (h : Par cs cs' e φ) {x : B' →₀ ℝ} {i : B} : E e x = -simpleRoot i ↔ ∃ k, e k = i ∧ x = -simpleRoot k := by
  constructor
  · intro hx
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      exact ⟨k, rfl, h.E_inj (by rw [hx, map_neg, E_simple])⟩
    · have h1 := E_off x hi
      rw [hx, nsr_apply, ite_eq_left rfl] at h1; norm_num at h1
  · rintro ⟨k, rfl, rfl⟩; rw [map_neg, E_simple]

omit [Finite W] [Finite W'] [Fintype B] [Fintype B'] in
theorem Par.Neg_iff (h : Par cs cs' e φ) {x : B' →₀ ℝ} : Neg (E e x) ↔ Neg x :=
  ⟨fun ⟨_, hi⟩ => by obtain ⟨k, _, hk⟩ := h.neg_iff.1 hi; exact ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨e k, h.neg_iff.2 ⟨k, rfl, hk⟩⟩⟩

theorem Par.mu (h : Par cs cs' e φ) (x : B' →₀ ℝ) (k : B') (c' : List B') : mu M (c'.map e) (E e x) (e k) = mu M' c' x k := by
  unfold L84F.mu; rw [h.eu, h.app]; simp only [h.Neg_iff]

theorem Par.pos (h : Par cs cs' e φ) {x : B' →₀ ℝ} (hx : x ∈ positiveRoots cs') : E e x ∈ positiveRoots cs := by
  obtain ⟨⟨z, k, hz⟩, hnn⟩ := hx
  refine ⟨⟨φ z, e k, ?_⟩, fun i => ?_⟩
  · rw [← hz, ← E_simple]; exact h.gr z _
  · by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi; rw [h.app]; exact hnn k
    · rw [E_off x hi]

theorem Par.lab (h : Par cs cs' e φ) {c' : List B'} (hc' : IsCoxWord c') {b : B →₀ ℝ} : IsLab cs (c'.map e) b ↔ ∃ a, IsLab cs' c' a ∧ E e a = b := by
  have hm : ∀ i, i ∈ c'.map e ↔ ∃ k, e k = i := fun i => by rw [List.mem_map]; exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, hc'.2 k, hk⟩⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨a, ha, hab⟩ := descent cs cs' e h.inj h.mat b h1 fun i hi => h2 i fun hh => by obtain ⟨k, hk⟩ := (hm i).1 hh; exact hi k hk
      exact ⟨a, Or.inl ⟨ha, fun k hk => absurd (hc'.2 k) hk⟩, hab⟩
    · obtain ⟨k, rfl⟩ := (hm i).1 hi
      exact ⟨-simpleRoot k, Or.inr ⟨k, hc'.2 k, rfl⟩, by rw [map_neg, E_simple]⟩
  · rintro ⟨a, h1 | ⟨k, hk, rfl⟩, rfl⟩
    · exact Or.inl ⟨h.pos h1.1, fun i hi => E_off a fun hh => hi ((hm i).2 hh)⟩
    · exact Or.inr ⟨e k, List.mem_map_of_mem hk, by rw [map_neg, E_simple]⟩

theorem Par.cmp (h : Par cs cs' e φ) (c' : List B') (a b : B' →₀ ℝ) : Cmp M (c'.map e) (E e a) (E e b) ↔ Cmp M' c' a b := by
  have h1 : ∀ x y : B' →₀ ℝ, L84F.pr (E e y) (L84F.eu M (c'.map e) (E e x)) = L84F.pr y (L84F.eu M' c' x) := fun x y => by
    rw [h.pr]; exact congrArg _ (funext fun k => h.eu x k c')
  have h2 : ∀ x y : B' →₀ ℝ, (∀ i, E e x = -simpleRoot i → E e y i = 0) ↔ ∀ k, x = -simpleRoot k → y k = 0 := fun x y =>
    ⟨fun hh k hk => by rw [← h.app y k]; exact hh _ (h.neg_iff.2 ⟨k, rfl, hk⟩), fun hh i hi => by
      obtain ⟨k, rfl, hk⟩ := h.neg_iff.1 hi; rw [h.app]; exact hh k hk⟩
  unfold Cmp; rw [h1, h1, h.Neg_iff, h.Neg_iff, h2, h2]

/-- The vertex map from the complex of `W'` to the complex of the smaller word in `W`. -/
noncomputable def Psi (cs : CoxeterSystem M W) (e : B' → B) (c' : List B') (v : CPFVtx B') : CPFVtx B := ⟨E e v.root, MSL.pj cs (c'.map e) (E e v.pt)⟩

theorem Par.psi_inj (h : Par cs cs' e φ) {c' : List B'} (hc' : IsCoxWord c') : Function.Injective (Psi cs e c') := by
  intro u v huv
  have h1 := h.E_inj (congrArg CPFVtx.root huv)
  have h2 : u.pt = v.pt := crd_injective cs' fun k => by
    have := (MSL.pj_eq_iff cs).1 (congrArg CPFVtx.pt huv) (e k) (List.mem_map_of_mem (hc'.2 k))
    rwa [h.crd, h.crd] at this
  cases u; cases v; simp only at h1 h2; rw [h1, h2]

theorem Par.inP (h : Par cs cs' e φ) {c' : List B'} (hc' : IsCoxWord c') (z : W') : MSL.InP cs (c'.map e) (φ z) := by
  induction z using cs'.simple_induction with
  | simple k => rw [h.sim]; exact MSL.InP.simple cs (List.mem_map_of_mem (hc'.2 k))
  | one => rw [map_one]; exact MSL.InP.one cs _
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb

theorem Par.range (h : Par cs cs' e φ) {l : List B} (hr : ∀ j, j ∉ l ↔ ∃ k, e k = j) : φ.range = F16.parabolic cs {j | j ∉ l} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    induction z using cs'.simple_induction with
    | simple k => rw [h.sim]; exact Subgroup.subset_closure ⟨e k, (hr _).2 ⟨k, rfl⟩, rfl⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  · refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨k, rfl⟩ := (hr j).1 hj
    exact ⟨cs'.simple k, h.sim k⟩

/-- An element of the pointwise fixer comes from `W'`. -/
theorem Par.of_inP (h : Par cs cs' e φ) {l : List B} (hr : ∀ j, j ∉ l ↔ ∃ k, e k = j) {c1 : List B} (hc1 : ∀ i, i ∈ c1 ↔ i ∉ l) {u : W} (hu : MSL.InP cs c1 u) : ∃ z, φ z = u := by
  have h1 : u ∈ F25.parabolic cs {j | j ∈ l}ᶜ := by
    refine (F25.Glue.fixer_fundamentalWeights cs (ω := fun i => (2 : ℝ) • MSL.wt cs i) (fun i j => ?_) {j | j ∈ l} u).1 fun i hi => ?_
    · rw [map_smul, smul_eq_mul]; exact MSL.crd_wt cs i j
    · have h2 := hu i fun hh => (hc1 i).1 hh hi
      change L84F.gr cs u ((2 : ℝ) • MSL.wt cs i) = _
      rw [map_smul, h2]
  have h2 : u ∈ φ.range := by rw [h.range hr]; exact h1
  exact h2

theorem Par.psi_vx (h : Par cs cs' e φ) {c' : List B'} (hc' : IsCoxWord c') (z : W') (a : B' →₀ ℝ) :
    Psi cs e c' (MSL.vx cs' c' z a) = MSL.vx cs (c'.map e) (φ z) (E e a) := by
  unfold Psi MSL.vx
  simp only [pj_full cs' hc']
  rw [← h.gr]
  congr 1
  refine MSL.pj_gr_congr (h.inP hc' z) ((MSL.pj_eq_iff cs).2 fun j hj => ?_)
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj
  rw [h.crd, crd_ray, crd_ray, h.mu]

/-- **The complex of `W'` in `W`.** -/
theorem Par.image (h : Par cs cs' e φ) {l : List B} (hr : ∀ j, j ∉ l ↔ ∃ k, e k = j) {c' : List B'} (hc' : IsCoxWord c') (D : Set (B →₀ ℝ)) :
    (MSL.Kc cs' c' {a | E e a ∈ D}).image (Finset.image (Psi cs e c')) = MSL.Kc cs (c'.map e) D := by
  have hc1 : ∀ i, i ∈ c'.map e ↔ i ∉ l := fun i => by rw [hr, List.mem_map]; exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, hc'.2 k, hk⟩⟩
  have himg : ∀ (f : Finset (B' →₀ ℝ)) (z : W'), (f.image (MSL.vx cs' c' z)).image (Psi cs e c') = (f.image (E e)).image (MSL.vx cs (c'.map e) (φ z)) := fun f z => by
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun a _ => h.psi_vx hc' z a
  ext F
  rw [Finset.mem_image, MSL.mem_Kc]
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨f, z, hf, hfD, _, rfl⟩ := MSL.mem_Kc.1 hG
    refine ⟨f.image (E e), φ z, ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, fun a ha => ?_, h.inP hc' z, himg f z⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha; exact (h.lab hc').2 ⟨x, hf.1 x hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      exact (h.cmp c' x y).2 (hf.2 x hx y hy fun e => hab (by rw [e]))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha; exact hfD x hx
  · rintro ⟨f, u, hf, hfD, hu, rfl⟩
    obtain ⟨z, rfl⟩ := h.of_inP hr hc1 hu
    have hf' : (f.preimage (E e) h.E_inj.injOn).image (E e) = f := by
      ext b; rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.1 ha
      · intro hb; obtain ⟨a, _, rfl⟩ := (h.lab hc').1 (hf.1 b hb); exact ⟨a, Finset.mem_preimage.2 hb, rfl⟩
    refine ⟨(f.preimage (E e) h.E_inj.injOn).image (MSL.vx cs' c' z), MSL.mem_Kc.2 ⟨_, z, ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, fun a ha => hfD _ (Finset.mem_preimage.1 ha), fun i hi => absurd (hc'.2 i) hi, rfl⟩, ?_⟩
    · obtain ⟨x, hx, hxa⟩ := (h.lab hc').1 (hf.1 _ (Finset.mem_preimage.1 ha)); rw [← h.E_inj hxa]; exact hx
    · exact (h.cmp c' a b).1 (hf.2 _ (Finset.mem_preimage.1 ha) _ (Finset.mem_preimage.1 hb) fun hh => hab (h.E_inj hh))
    · rw [himg, hf']

theorem E_tw {τ : Equiv.Perm B} {τ' : Equiv.Perm B'} (hτ' : ∀ k, e (τ' k) = τ (e k)) (x : B' →₀ ℝ) : E e (MSTHM2.tw τ' x) = MSTHM2.tw τ (E e x) := by
  change Finsupp.mapDomain e (Finsupp.mapDomain τ' x) = Finsupp.mapDomain τ (Finsupp.mapDomain e x)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, show e ∘ τ' = τ ∘ e from funext hτ']

theorem Par.rel (h : Par cs cs' e φ) {l : List B} (hr : ∀ j, j ∉ l ↔ ∃ k, e k = j) {c' : List B'} (hc' : IsCoxWord c') {τ : Equiv.Perm B} {τ' : Equiv.Perm B'}
    (hτ' : ∀ k, e (τ' k) = τ (e k)) {w' : W'} (hT : MSL.Tws cs (c'.map e) τ (φ w')) (D : Set (B →₀ ℝ)) :
    MSL.Rel (orbitC (MSL.Kc cs' c' {a | E e a ∈ D}) (MSL.Tm cs' c' τ' w')) (orbitC (MSL.Kc cs (c'.map e) D) (MSL.Tm cs (c'.map e) τ (φ w'))) := by
  have h1 := MSL.orbit_rel (MSL.Kc cs' c' {a | E e a ∈ D}) (MSL.Tm cs' c' τ' w') (MSL.Tm cs (c'.map e) τ (φ w')) (Psi cs e c') Set.univ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (h.psi_inj hc').injOn fun s _ v _ => by
      unfold MSL.Tm Psi
      simp only [pj_full cs' hc']
      rw [E_tw hτ', MSL.Am_congr hT (MSL.pj_pj cs (fun _ h => h) _)]
      unfold MSL.Am
      rw [← h.gr, E_tw hτ']
  rwa [h.image hr hc'] at h1

end Para

theorem unitProof_P3LK : UNIT_P3LK := by
  intro B W _ M _ _ cs c hc τ hτ hτc w D hD hDτ l hl q hq hqr
  refine ⟨?_, ?_⟩
  · obtain ⟨cs', h1, _⟩ := F57.Shared.parabolicCoxeter cs {j | j ∉ l}
    exact ⟨cs', h1⟩
  intro B' W' _ M' _ _ cs' e he hr hM c' hc' τ' hτ'
  obtain ⟨φ, h⟩ := exists_phi cs cs' he hM
  have hcox' : IsCoxWord c' := by
    refine ⟨List.Nodup.of_map e (by rw [hc']; exact hc.1.filter _), fun k => ?_⟩
    have h1 : e k ∈ c'.map e := by rw [hc', List.mem_filter]; exact ⟨hc.2 _, by simpa using (hr _).2 ⟨k, rfl⟩⟩
    exact (List.mem_map_of_injective he).1 h1
  have hT := MSL.tws_full cs hc hτ hτc w
  have hτM : ∀ k m, M' (τ' k) (τ' m) = M' k m := fun k m => by rw [hM, hM, hτ', hτ', hτ]
  -- the orbit
  obtain ⟨hln, i₀, hi₀, hlk⟩ := hl
  have hfin : ∀ i j, i ∈ l → j ∈ l → ∃ k : ℕ, (τ ^ k) i = j := fun i j hi hj => by
    obtain ⟨a, rfl⟩ := (hlk i).1 hi
    obtain ⟨b, rfl⟩ := (hlk j).1 hj
    have hN : 0 < orderOf τ := orderOf_pos τ
    refine ⟨b + (orderOf τ * a - a), ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have : b + (orderOf τ * a - a) + a = b + orderOf τ * a := by
      have : a ≤ orderOf τ * a := Nat.le_mul_of_pos_left a hN
      omega
    rw [this, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  have hstab : ∀ i, τ i ∈ l ↔ i ∈ l := fun i => by
    constructor
    · intro hi
      obtain ⟨a, ha⟩ := (hlk _).1 hi
      refine (hlk i).2 ⟨orderOf τ - 1 + a, ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply, ha, ← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos τ), pow_orderOf_eq_one]; rfl
    · intro hi
      obtain ⟨a, rfl⟩ := (hlk _).1 hi
      exact (hlk _).2 ⟨a + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hOrb : MSL.Orb τ (fun i => i ∈ l) := ⟨hstab, hfin⟩
  have hm1 : ∀ i, i ∈ c'.map e ↔ i ∉ l := fun i => by rw [hc', List.mem_filter]; simp [hc.2 i]
  have hCut : MSL.Cut M c (c'.map e) (fun i => i ∈ l) := by
    refine ⟨fun i => ⟨fun _ => ?_, fun _ => hc.2 i⟩, fun i hi => (hm1 i).1 hi, fun a ha j hj => ?_⟩
    · by_cases hi : i ∈ l
      · exact Or.inr hi
      · exact Or.inl ((hm1 i).2 hi)
    · rw [hc', cut_word hc.1 (fun i => i ∈ l) a ha j ((hm1 j).1 hj)]
      congr 2; exact funext fun i => by congr
  -- the atom
  rw [cpfD_eq cs hc, ← Tm_full cs hc] at hq ⊢
  have hKc := MSL.Kc_complex cs c D
  have hOc := F16.OrbitApi.orbitC_isComplex (MSL.Kc cs c D) (MSL.Tm cs c τ w) hKc
  have hqK : q.val ∈ MSL.Kc cs c D := by
    have := (F16.OrbitApi.mem_orbitC_iff.1 hq).2
    simpa using this
  have hID : ∀ i, i ∈ l → -simpleRoot i ∈ D := fun i hi => by
    have h1 : (-simpleRoot i : B →₀ ℝ) ∈ {a | ∃ v ∈ q.val, v.root = a} := by rw [hqr]; exact ⟨i, hi, rfl⟩
    obtain ⟨v, hv, hvr⟩ := h1
    obtain ⟨f, z, _, hfD, _, he⟩ := MSL.mem_Kc.1 hqK
    rw [he] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    rw [← hvr]; exact hfD a ha
  obtain ⟨v, hv, hvr⟩ : (-simpleRoot i₀ : B →₀ ℝ) ∈ {a | ∃ v ∈ q.val, v.root = a} := by rw [hqr]; exact ⟨i₀, hi₀, rfl⟩
  obtain ⟨w1, g, hTw, hTw', hg, hconj, hrel⟩ := MSL.orbit_link hCut hT hOrb hID hq hv hi₀ hvr
  obtain ⟨w', rfl⟩ := h.of_inP hr hm1 hTw'.inP
  -- `τ'` fixes `c'`
  have hfix : cs'.wordProd (c'.map τ') = cs'.wordProd c' := by
    refine prod_of_eu cs' ⟨hcox'.1.map τ'.injective, fun i => List.mem_map.2 ⟨τ'.symm i, hcox'.2 _, τ'.apply_symm_apply i⟩⟩ hcox' fun a j => ?_
    obtain ⟨b, rfl⟩ := (MSTHM2.tw τ').surjective_of_injective (MSL.tw_inj τ') a
    obtain ⟨m, rfl⟩ := τ'.surjective j
    rw [MSL.eu_map' hτM, ← h.eu, ← h.eu, E_tw hτ', hτ', hTw'.eu]
  have hT' := MSL.tws_full cs' hcox' hτM hfix w'
  refine ⟨⟨φ, h.phi_inj, h.sim, h.range hr⟩, hcox', hτM, hfix, w', ?_, ?_⟩
  · rw [cpfD_eq cs' hcox', ← Tm_full cs' hcox']
    exact F16.Glue.simpIso_trans _ _ _ (rel_iso (link_complex hOc hq) hrel)
      (F16.Glue.simpIso_symm _ _ (rel_iso (F16.OrbitApi.orbitC_isComplex _ _ (MSL.Kc_complex cs' c' _)) (h.rel hr hcox' hτ' hTw' D)))
  · have b1 := MSL.base_shellable hT
    have b2 := (MSL.orbit_conj hT hTw hg hconj (MSL.NegL B)).down b1.1
    have b3 := MSL.base_dim hCut hTw hTw' hOrb hi₀ b2.1
    have b4 := MSL.base_shellable hT'
    have b5 := h.rel hr hcox' hτ' hTw' (MSL.NegL B)
    have b6 : {a | E e a ∈ MSL.NegL B} = MSL.NegL B' := Set.ext fun a => h.Neg_iff
    rw [b6] at b5
    have b7 := b5.down b4.1
    rw [ker_eq cs hc, ker_eq cs' hcox']
    have b8 := b1.2; have b9 := b4.2; have b10 := b2.2; have b11 := b3.2; have b12 := b7.2
    omega

end P3LK
