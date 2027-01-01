/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Library.StepsL1l.M035
public import Library.StepsL1l.M053

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM5Aux

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM1Aux DNM4AAux

private theorem reflect_pos {n v : ℕ} (hv : v < n) (a : ℤ) :
    ((a - (((a - v) % n).toNat : ℤ)) % n).toNat = v := by
  have hpos : (0 : ℤ) < n := by omega
  have hvmod : (v : ℤ) % n = v := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpos))]
  rw [Int.sub_emod a, Int.emod_emod, ← Int.sub_emod]
  rw [sub_sub_cancel, hvmod]
  simp

private theorem ref_twice {n : ℕ} (F : Fold) {E : PE} (he : E ∈ polyElems n) :
    Ref n F (Ref n F E) = E := by
  cases E with
  | P v L =>
    have hv := (p_mem.mp he).1
    apply congrArg (fun t => PE.P t L)
    change ((cen F - (((cen F - v - L) % n).toNat : ℤ) - L) % n).toNat = v
    rw [sub_right_comm (cen F) (v : ℤ) (L : ℤ), sub_right_comm (cen F) _ (L : ℤ)]
    exact reflect_pos hv (cen F - L)
  | D v c =>
    obtain ⟨hv,hc⟩ := d_mem.mp he
    simp only [Ref, PE.D.injEq]
    refine ⟨reflect_pos hv _, ?_⟩
    cases h : swapCol n F <;> simp [h] <;> omega

private theorem ref_chord (n : ℕ) (F : Fold) (E : PE) :
    isChord (Ref n F E) = isChord E := by cases E <;> rfl

private theorem eps_cases (n : ℕ) (F : Fold) (E : PE) : eps n F E = 1 ∨ eps n F E = -1 := by
  unfold eps
  split <;> simp

/-- Positions contributing to a diameter use the two ordinary windows and possibly
the position just below the first window. -/
private theorem diam_coord {n : ℕ} (hn : 4 ≤ n) (v c k : ℕ) (hk : k < n-1) :
    ∃ i s, i ≤ n-2 ∧ Dl n (pos n (.D v c) k) i s ∧
      uvec n (pos n (.D v c) k) = one n i s := by
  let p := pos n (.D v c) k
  have hb := d_bounds hn v c
  dsimp only at hb
  by_cases h : lo n ≤ p
  · obtain ⟨i,s,hi',hs,he⟩ := locate hn h (by dsimp [p,pos,hi,m]; omega)
    exact ⟨i,s,hi',Or.inl hs,he⟩
  · have h₁ : lo n ≤ p + m n := by dsimp [p,pos,lo,m] at *; omega
    have h₂ : p + m n ≤ hi n := by dsimp [p,pos,lo,hi,m] at *; omega
    refine ⟨_, -1, kap_le h₁ h₂ hn, Or.inr ⟨rfl,kap_spec _⟩, ?_⟩
    have he := u_anti hn p
    rw [u_base hn h₁ h₂] at he
    simpa [← one_pos, one_neg] using congrArg Neg.neg he.symm

private theorem diam_sum {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) (i : Fin n) :
    usum n (.D v c) i = 0 ∨ usum n (.D v c) i = 1 ∨ usum n (.D v c) i = -1 := by
  classical
  let E := PE.D v c
  change (∑ k ∈ Finset.range (n-1), uvec n (pos n E k)) i = 0 ∨ _
  change (∑ k ∈ Finset.range (n-1), uvec n (pos n E k)) i = 0 ∨
    (∑ k ∈ Finset.range (n-1), uvec n (pos n E k)) i = 1 ∨
    (∑ k ∈ Finset.range (n-1), uvec n (pos n E k)) i = -1
  simp only [Finset.sum_apply]
  by_cases occurs : ∃ k < n-1, uvec n (pos n E k) i ≠ 0
  · obtain ⟨k,hk,hv⟩ := occurs
    obtain ⟨j,s,hj,hs,hu⟩ := diam_coord hn v c k hk
    have hij : i.val = j := by by_contra h; simp [E,hu,one,h] at hv
    subst j
    rw [Finset.sum_eq_single k]
    · rcases dl_sign hs with h|h <;> simp [E,hu,one,h]
    · intro b hb hbk
      have hb' := Finset.mem_range.mp hb
      obtain ⟨j,t,hj',ht,hu'⟩ := diam_coord hn v c b hb'
      have hne : i.val ≠ j := by
        rintro rfl
        dsimp [Dl,loc,K,m,pos] at hs ht
        omega
      simp [E,hu',one,hne]
    · simp [hk]
  · push_neg at occurs
    exact Or.inl (Finset.sum_eq_zero fun k hk => occurs k (Finset.mem_range.mp hk))

private theorem frame_bound {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : E ∈ polyElems n) (i : Fin n) :
    -2 ≤ xtwo n E i ∧ xtwo n E i ≤ 2 := by
  cases E with
  | P v L =>
    have hh := (frame_shape hn (short_of he rfl) rfl).1 i
    omega
  | D v c =>
    have hh := diam_sum hn v c i
    by_cases h : c = 0 <;> by_cases hj : i.val = n-1 <;>
      simp [xtwo,h,ev,hj] at hh ⊢ <;> omega

abbrev vertex (n : ℕ) (u : SPerm n) (E : PE) := (Theta n E, fvec n u E)

theorem cpf (hb : BIJ) {n : ℕ} (hn : 4 ≤ n) (σ : Finset (Vec n × Vec n)) :
    σ ∈ cpfC n ↔ IsFace n σ := by
  classical
  rw [cpfC, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨f,hf,_,u,_,rfl⟩ := h
  intro p hp
  obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
  apply Finset.mem_product.mpr
  refine ⟨(hb n hn).1 ▸ Finset.mem_image_of_mem _ (hf hE), ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := frame_bound hn (hf hE) (u.1.symm i)
  cases hs : u.2 i <;> simp [spAct,hs] <;> omega

private def labDomain {n : ℕ} (E : PE) (y : Vec n) :=
  isChord E = true → ∀ i, ∃ k : ℤ, y i = 2*k

private theorem vec_domain {n : ℕ} (u : SPerm n) (E : PE) : labDomain E (fvec n u E) := by
  intro hc i
  unfold fvec spAct
  rw [frame_scale hc]
  exact ⟨_,mul_left_comm _ _ _⟩

private theorem scaled_domain {n : ℕ} (F : Fold) (w : SPerm n) (E : PE) (y : Vec n)
    (hy : labDomain E y) : labDomain (Ref n F E) (eps n F E • spAct w y) := by
  intro hc i
  rw [ref_chord] at hc
  obtain ⟨k,hk⟩ := hy hc (w.1.symm i)
  refine ⟨eps n F E * (if w.2 i then -1 else 1) * k,?_⟩
  change eps n F E * ((if w.2 i then -1 else 1) * y (w.1.symm i)) = _
  rw [hk]
  ring

private theorem lab_inj {n : ℕ} {E : PE} {y z : Vec n} (s : Bool)
    (hy : labDomain E y) (hz : labDomain E z) (h : sideLab E y s = sideLab E z s) : y = z := by
  funext i
  have hi := congrFun h i
  by_cases hc : isChord E = true
  · obtain ⟨a,ha⟩ := hy hc i
    obtain ⟨b,hb⟩ := hz hc i
    cases s <;> simp [sideLab,hc,lab,ha,hb] at hi <;> omega
  · cases s <;> simpa [sideLab,hc,labD] using hi

private theorem lab_transport {n : ℕ} (F : Fold) (w : SPerm n) (E : PE) (y : Vec n)
    (hy : labDomain E y) (s : Bool) :
    sideLab (Ref n F E) (eps n F E • spAct w y) (refSide n F E s).2 =
    spAct w (sideLab E y s) := by
  funext i
  by_cases hc : isChord E = true
  · obtain ⟨k,hk⟩ := hy hc (w.1.symm i)
    rcases eps_cases n F E with h|h <;> cases s <;> cases hw : w.2 i <;>
      simp [refSide,sideLab,ref_chord,hc,h,lab,spAct,hw,hk] <;> omega
  · rcases eps_cases n F E with h|h <;> cases s <;> cases hw : w.2 i <;>
      simp [refSide,sideLab,ref_chord,hc,h,labD,spAct,hw]

private theorem act_vertex (hb : BIJ) (hp : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (F : Fold) (w u : SPerm n) {E : PE} (he : E ∈ polyElems n) :
    gAct n F w (vertex n u E) = (Theta n (Ref n F E),eps n F E • spAct w (fvec n u E)) := by
  obtain ⟨_,ha,hs⟩ := (hp hb n hn).1 F E he
  exact Prod.ext ha (congrArg (fun a : ℤ => a • spAct w (fvec n u E)) hs)

private theorem sigma_fixed (hb : BIJ) (hp : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (F : Fold) (w u : SPerm n) {f : Finset PE} (hf : f ⊆ polyElems n) :
    gImg n F w (sigma n f u) = sigma n f u ↔
      ∀ E ∈ f, Ref n F E ∈ f ∧ gAct n F w (vertex n u E) = vertex n u (Ref n F E) := by
  constructor
  · intro fixed E he
    have hm : gAct n F w (vertex n u E) ∈ gImg n F w (sigma n f u) :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he)
    rw [fixed] at hm
    obtain ⟨D,hd,eq⟩ := Finset.mem_image.mp hm
    have hr := (hp hb n hn).1 F E (hf he)
    have e : D = Ref n F E := (hb n hn).2.1 (hf hd) hr.1
      ((congrArg Prod.fst eq).trans hr.2.1)
    subst D
    exact ⟨hd,eq.symm⟩
  · intro h
    change (f.image (vertex n u)).image (gAct n F w) = f.image (vertex n u)
    apply Finset.Subset.antisymm
    · intro p hmem
      obtain ⟨_,hm,rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hm
      rw [(h E he).2]
      exact Finset.mem_image_of_mem _ (h E he).1
    · intro p hmem
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hmem
      have hr := h E he
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hr.1,
        (h _ hr.1).2.trans (congrArg _ (ref_twice F (hf he)))⟩

private theorem trans_iff (hb : BIJ) (hp : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (F : Fold) (w u : SPerm n) {f : Finset PE} (hf : f ⊆ polyElems n) :
    gImg n F w (sigma n f u) = sigma n f u ↔ transCond n F w f u := by
  rw [sigma_fixed hb hp hn F w u hf]
  constructor
  · intro h
    constructor
    · apply Finset.Subset.antisymm
      · intro D hd
        obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hd
        exact (h E he).1
      · intro E he
        exact Finset.mem_image.mpr ⟨_,(h E he).1,ref_twice F (hf he)⟩
    · intro E he s
      have eq := (act_vertex hb hp hn F w u (hf he)).symm.trans (h E he).2
      have hy : eps n F E • spAct w (fvec n u E) = fvec n u (Ref n F E) := congrArg Prod.snd eq
      change sideLab (Ref n F E) (fvec n u (Ref n F E)) _ = _
      rw [← hy]
      exact lab_transport F w E _ (vec_domain u E) s
  · rintro ⟨hset,hl⟩ E he
    refine ⟨hset ▸ Finset.mem_image_of_mem (Ref n F) he, ?_⟩
    rw [act_vertex hb hp hn F w u (hf he)]
    refine Prod.ext ?_ ?_
    · rfl
    apply lab_inj (refSide n F E false).2 (scaled_domain F w E _ (vec_domain u E))
      (vec_domain u (Ref n F E))
    exact (lab_transport F w E _ (vec_domain u E) false).trans (hl E he false).symm

private theorem subface {n : ℕ} {σ τ : Finset (Vec n × Vec n)}
    (hσ : IsFace n σ) (hsub : τ ⊆ σ) : IsFace n τ := by
  classical
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := hσ
  let t := f.filter fun E => vertex n u E ∈ τ
  have ht : t ⊆ f := Finset.filter_subset _ _
  refine ⟨t,ht.trans hf,fun E he D hd => hc E (ht he) D (ht hd),u,hu,?_⟩
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp (hsub hp)
    exact Finset.mem_image_of_mem (vertex n u) (Finset.mem_filter.mpr ⟨he,hp⟩)
  · intro p hp
    obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp he).2

private theorem fixed_subface {n : ℕ} (F : Fold) (w : SPerm n) {σ : Finset (Vec n × Vec n)}
    (hσ : IsFace n σ) (hfix : gImg n F w σ = σ) (τ : Finset (Vec n × Vec n)) :
    (IsFace n τ ∧ τ ⊆ σ ∧ gImg n F w τ = τ) ↔ (τ ⊆ σ ∧ ∀ p ∈ τ, gAct n F w p ∈ τ) := by
  classical
  constructor
  · rintro ⟨_,ht,h⟩
    exact ⟨ht,fun _ hp => h ▸ Finset.mem_image_of_mem _ hp⟩
  · rintro ⟨ht,h⟩
    refine ⟨subface hσ ht,ht,?_⟩
    have hcard : (σ.image (gAct n F w)).card = σ.card := congrArg Finset.card hfix
    have hi := Finset.card_image_iff.mp hcard
    have hiτ : Set.InjOn (gAct n F w) (↑τ : Set (Vec n × Vec n)) :=
      fun _ hx _ hy e => hi (ht hx) (ht hy) e
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
    exact (Finset.card_image_of_injOn hiτ).ge

private theorem mem_kc {n : ℕ} {F : Fold} {w : SPerm n} {A : Finset (AtomC n)} :
    A ∈ Kc n F w ↔ (∀ a ∈ A, a.val ∈ gAtoms n F w) ∧ A.biUnion AtomC.val ∈ cpfC n := by
  classical
  rw [Kc,Finset.mem_filter,Finset.mem_powerset]
  apply and_congr_left
  intro _
  constructor
  · intro h a ha
    obtain ⟨s,hs,e⟩ := Finset.mem_map.mp (h ha)
    subst a
    exact hs
  · intro h a ha
    exact Finset.mem_map.mpr ⟨a.val,h a ha,rfl⟩

private theorem rank_fixed (hb : BIJ) (hp : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (F : Fold) (w : SPerm n) (f : Finset PE) (hf : f ⊆ polyElems n) (hc : IsCompat n f)
    (u : SPerm n) (hu : IsEven u) (fixed : gImg n F w (sigma n f u) = sigma n f u) :
    ∃ A ∈ Kc n F w, A.biUnion AtomC.val = sigma n f u ∧ A.card = (fOrbits n F f).card ∧
      ∀ A' ∈ Kc n F w, A'.biUnion AtomC.val = sigma n f u → A' = A := by
  classical
  let V := vertex n u
  let R := Ref n F
  let G := gAct n F w
  let P (E : PE) : Finset PE := {E,R E}
  let lift (q : Finset PE) : AtomC n := ⟨q.image V⟩
  let O := fOrbits n F f
  let A := O.image lift
  have action : ∀ E ∈ f, R E ∈ f ∧ G (V E) = V (R E) := (sigma_fixed hb hp hn F w u hf).mp fixed
  have inv (E) (he : E ∈ f) : R (R E) = E := ref_twice F (hf he)
  have back (E) (he : E ∈ f) : G (V (R E)) = V E :=
    (action _ (action E he).1).2.trans (congrArg V (inv E he))
  have pairVal (E) : (lift (P E)).val = {V E,V (R E)} := by simp [lift,P]
  have firstMem (E) : V E ∈ (lift (P E)).val := by
    rw [pairVal]
    exact Finset.mem_insert_self _ _
  have pairSub (E) (he : E ∈ f) : P E ⊆ f := by
    intro D hd
    rcases Finset.mem_insert.mp hd with rfl|h
    · exact he
    · exact Finset.mem_singleton.mp h ▸ (action E he).1
  have face : IsFace n (sigma n f u) := ⟨f,hf,hc,u,hu,rfl⟩
  have pairFace (E) (he : E ∈ f) : (lift (P E)).val ∈ cpfC n :=
    (cpf hb hn _).mpr (subface face (Finset.image_subset_image (pairSub E he)))
  have pairFixed (E) (he : E ∈ f) : gImg n F w (lift (P E)).val = (lift (P E)).val := by
    rw [pairVal]
    change ({V E,V (R E)} : Finset _).image G = _
    simp [Finset.image_insert,(action E he).2,back E he,Finset.pair_comm]
  have closed {s : Finset (Vec n × Vec n)} (hs : gImg n F w s = s) {p} (hm : p ∈ s) :
      G p ∈ s := hs ▸ Finset.mem_image_of_mem _ hm
  have containsPair (E) (he : E ∈ f) {s : Finset (Vec n × Vec n)}
      (hs : gImg n F w s = s) (hv : V E ∈ s) : (lift (P E)).val ⊆ s := by
    rw [pairVal]
    intro p hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · exact hv
    · simpa only [(action E he).2] using closed hs hv
  have pairAtom (E) (he : E ∈ f) : (lift (P E)).val ∈ gAtoms n F w := by
    apply Finset.mem_filter.mpr
    refine ⟨pairFace E he,⟨V E,firstMem E⟩,pairFixed E he,?_⟩
    intro t _ ht hne htfix
    obtain ⟨p,hp'⟩ := hne
    have hm := ht hp'
    rw [pairVal] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    apply Finset.Subset.antisymm ht
    apply containsPair E he htfix
    rcases hm with rfl|rfl
    · exact hp'
    · exact back E he ▸ closed htfix hp'
  have identify (E) (he : E ∈ f) (a : AtomC n) (ha : a.val ∈ gAtoms n F w)
      (hv : V E ∈ a.val) : lift (P E) = a := by
    obtain ⟨_,_,hfix,hmin⟩ := Finset.mem_filter.mp ha
    have incl := containsPair E he hfix hv
    have e := hmin _ (pairFace E he) incl ⟨V E,firstMem E⟩ (pairFixed E he)
    exact congrArg AtomC.mk e
  have orbitIn (E) (he : E ∈ f) : lift (P E) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he)
  have cover : A.biUnion AtomC.val = sigma n f u := by
    apply Finset.Subset.antisymm
    · intro p hmem
      obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.image_subset_image (f := V) (pairSub E he) hv
    · intro p hmem
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_biUnion.mpr ⟨_,orbitIn E he,firstMem E⟩
  have atoms : ∀ a ∈ A, a.val ∈ gAtoms n F w := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hq
    exact pairAtom E he
  refine ⟨A,mem_kc.mpr ⟨atoms,by rw [cover]; exact (cpf hb hn _).mpr face⟩,cover,?_,?_⟩
  · apply Finset.card_image_of_injOn
    have sub {q : Finset PE} (hq : q ∈ O) : q ⊆ f := by
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hq
      exact pairSub E he
    intro q hq t ht hqt
    have eq : q.image V = t.image V := congrArg AtomC.val hqt
    have cancel {a b : Finset PE} (ha : a ⊆ f) (hb' : b ⊆ f) (e : a.image V = b.image V) :
        a ⊆ b := by
      intro E he
      have hm : V E ∈ b.image V := e ▸ Finset.mem_image_of_mem V he
      obtain ⟨D,hd,hh⟩ := Finset.mem_image.mp hm
      have de : D = E := (hb n hn).2.1 (hf (hb' hd)) (hf (ha he)) (congrArg Prod.fst hh)
      exact de ▸ hd
    exact Finset.Subset.antisymm (cancel (sub hq) (sub ht) eq) (cancel (sub ht) (sub hq) eq.symm)
  · intro B hB hcover
    have batoms := (mem_kc.mp hB).1
    apply Finset.Subset.antisymm
    · intro b hmem
      obtain ⟨p,hpb⟩ := (Finset.mem_filter.mp (batoms b hmem)).2.1
      have hm : p ∈ B.biUnion AtomC.val := Finset.mem_biUnion.mpr ⟨b,hmem,hpb⟩
      rw [hcover] at hm
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hm
      exact identify E he b (batoms b hmem) hpb ▸ orbitIn E he
    · intro a ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hq
      have hm : V E ∈ B.biUnion AtomC.val := by rw [hcover]; exact Finset.mem_image_of_mem V he
      obtain ⟨b,hmem,hv⟩ := Finset.mem_biUnion.mp hm
      exact (identify E he b (batoms b hmem) hv).symm ▸ hmem

end DNM5Aux

theorem unitProof_TRANSDIM : DNM5.TRANSDIM := by
  intro hb hp n hn F w hw
  refine ⟨DNM5Aux.cpf hb hn, ?_, ?_, ?_, ?_⟩
  · intro E he u s
    rw [DNM5Aux.act_vertex hb hp hn F w u he]
    exact ⟨rfl, DNM5Aux.lab_transport F w E _ (DNM5Aux.vec_domain u E) s⟩
  · intro f hf _ u _
    exact DNM5Aux.trans_iff hb hp hn F w u hf
  · intro σ hσ fixed τ
    exact DNM5Aux.fixed_subface F w hσ fixed τ
  · intro f hf hc u hu fixed
    exact ⟨fun _ he => DNM5Aux.ref_twice F (hf he), DNM5Aux.rank_fixed hb hp hn F w f hf hc u hu fixed⟩
