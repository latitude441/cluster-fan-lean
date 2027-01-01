/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base018.JoinApi
public import Library.Base018.StabApi
public import Library.Base018.PieceA
public import Library.Base016.Main
public import Library.Base013.Para
public import Mathlib.GroupTheory.NoncommPiCoprod

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

namespace OptApi

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

/-- A vertex of `X` is an element whose singleton is a face. -/
theorem mem_verts_iff_singleton {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (v : V) :
    v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

/-- Simplicial automorphisms compose. -/
theorem isSimpAut_comp {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T₁ T₂ : V → V)
    (h₁ : IsSimpAut X T₁) (h₂ : IsSimpAut X T₂) : IsSimpAut X (T₁ ∘ T₂) := by
  refine ⟨h₁.1.comp h₂.1, fun s hs => ?_⟩
  have hs' : s.image T₂ ⊆ verts X := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact h₂.1.mapsTo (hs hv)
  rw [h₂.2 s hs, h₁.2 _ hs', Finset.image_image]

/-- Transport of a simplicial automorphism along an equivalence of vertex types that matches the faces. -/
theorem isSimpAut_of_equiv {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (X : Finset (Finset V)) (X' : Finset (Finset V')) (e : V ≃ V') (T : V → V) (T' : V' → V')
    (hface : ∀ s : Finset V, s.map e.toEmbedding ∈ X' ↔ s ∈ X)
    (hT : ∀ v ∈ verts X, T' (e v) = e (T v)) (h : IsSimpAut X T) : IsSimpAut X' T' := by
  have hv : ∀ v, e v ∈ verts X' ↔ v ∈ verts X := by
    intro v
    rw [mem_verts_iff_singleton, mem_verts_iff_singleton, ← hface, Finset.map_singleton]
    rfl
  have hv' : ∀ x, x ∈ verts X' ↔ e.symm x ∈ verts X := by
    intro x
    rw [← hv, Equiv.apply_symm_apply]
  have hTx : ∀ x, e.symm x ∈ verts X → T' x = e (T (e.symm x)) := by
    intro x hx
    rw [← hT _ hx, Equiv.apply_symm_apply]
  obtain ⟨⟨hmaps, hinj, hsurj⟩, hfaces⟩ := h
  refine ⟨⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_, fun x hx => ?_⟩, fun s hs => ?_⟩
  · have hx0 : e.symm x ∈ verts X := (hv' x).mp hx
    refine Finset.mem_coe.mpr ?_
    rw [hTx x hx0, hv]
    exact hmaps hx0
  · have hx0 : e.symm x ∈ verts X := (hv' x).mp hx
    have hx0' : e.symm x' ∈ verts X := (hv' x').mp hx'
    rw [hTx x hx0, hTx x' hx0'] at hxx'
    exact e.symm.injective (hinj hx0 hx0' (e.injective hxx'))
  · have hx0 : e.symm x ∈ verts X := (hv' x).mp hx
    obtain ⟨u, hu, hTu⟩ := hsurj hx0
    refine ⟨e u, (hv u).mpr hu, ?_⟩
    rw [hT u hu, hTu, Equiv.apply_symm_apply]
  · obtain ⟨t, rfl⟩ : ∃ t : Finset V, s = t.map e.toEmbedding := by
      refine ⟨s.map e.symm.toEmbedding, ?_⟩
      ext x
      simp
    have htv : t ⊆ verts X := fun v hvt => (hv v).mp (hs (Finset.mem_map_of_mem _ hvt))
    have himg : (t.map e.toEmbedding).image T' = (t.image T).map e.toEmbedding := by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨T v, ⟨v, hv, rfl⟩, (hT v (htv hv)).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨e v, ⟨v, hv, rfl⟩, hT v (htv hv)⟩
    rw [himg, hface, hface]
    exact hfaces t htv

section ActW

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a . (b . v) = (a b) . -/
theorem act_act (cs : CoxeterSystem M W) (a b : W) (v : CPFVtx B) :
    act cs a (act cs b v) = act cs (a * b) v := by
  show CPFVtx.mk v.root (CoxeterSystem.geometricRepresentation cs a
      (CoxeterSystem.geometricRepresentation cs b v.pt)) =
    CPFVtx.mk v.root (CoxeterSystem.geometricRepresentation cs (a * b) v.pt)
  rw [Glue.geometricRepresentation_mul_apply]

theorem act_one_apply (cs : CoxeterSystem M W) (v : CPFVtx B) : act cs 1 v = v := by
  show CPFVtx.mk v.root (CoxeterSystem.geometricRepresentation cs 1 v.pt) = v
  rw [Glue.geometricRepresentation_one_apply]

theorem act_inv_act (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) : act cs u⁻¹ (act cs u v) = v := by
  rw [act_act, inv_mul_cancel, act_one_apply]

theorem act_act_inv (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) : act cs u (act cs u⁻¹ v) = v := by
  rw [act_act, mul_inv_cancel, act_one_apply]

/-- The `W` action maps vertices of `CPF(W)` to vertices. -/
theorem act_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) : act cs u v ∈ verts (cpf cs χ) := by
  rw [mem_verts_iff_singleton] at hv ⊢
  have h := act_mem_cpf cs χ {v} hv u
  rwa [Finset.image_singleton] at h

theorem isSimpAut_act [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W) :
    IsSimpAut (cpf cs χ) (act cs u) := by
  refine ⟨⟨fun v hv => act_mem_verts cs χ u v hv, fun v _ v' _ h => ?_,
      fun v hv => ⟨act cs u⁻¹ v, act_mem_verts cs χ u⁻¹ v hv, act_act_inv cs u v⟩⟩,
    fun s _ => ⟨fun hs => act_mem_cpf cs χ s hs u, fun hs => ?_⟩⟩
  · calc v = act cs u⁻¹ (act cs u v) := (act_inv_act cs u v).symm
      _ = act cs u⁻¹ (act cs u v') := by rw [h]
      _ = v' := act_inv_act cs u v'
  · have h := act_mem_cpf cs χ _ hs u⁻¹
    rwa [Finset.image_image, show act cs u⁻¹ ∘ act cs u = id from funext (act_inv_act cs u),
      Finset.image_id] at h

end ActW

section Target

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def tgtEquiv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) :
    CPFVtx B ≃ PVtx (targetPres cs χ hirr) where
  toFun v := toLex ⟨⟨0, Nat.one_pos⟩, v⟩
  invFun x := (ofLex x).2
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨j, v⟩ := x
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.eq_zero j
    rfl

theorem tgtEquiv_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (v : CPFVtx B) : tgtEquiv cs χ hirr v = toLex ⟨⟨0, Nat.one_pos⟩, v⟩ := rfl

/-- The faces of the one-factor target join are the images of the faces of `CPF(W)`. -/
theorem map_tgt_mem_cpfP_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (s : Finset (CPFVtx B)) :
    s.map (tgtEquiv cs χ hirr).toEmbedding ∈ cpfP (targetPres cs χ hirr) ↔ s ∈ cpf cs χ := by
  unfold cpfP
  rw [JoinApi.mem_joinF_iff]
  constructor
  · intro h
    obtain ⟨t, ht, hst⟩ := h ⟨0, Nat.one_pos⟩
    have hst' : s = t := by
      ext v
      exact ⟨fun hv => (hst v).mp ((Finset.mem_map' (tgtEquiv cs χ hirr).toEmbedding).mpr hv),
        fun hv => (Finset.mem_map' (tgtEquiv cs χ hirr).toEmbedding).mp ((hst v).mpr hv)⟩
    rw [hst']
    exact ht
  · intro hs j
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.eq_zero j
    exact ⟨s, hs, fun v => Finset.mem_map' (tgtEquiv cs χ hirr).toEmbedding⟩

theorem tgt_mem_verts_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (v : CPFVtx B) :
    tgtEquiv cs χ hirr v ∈ verts (cpfP (targetPres cs χ hirr)) ↔ v ∈ verts (cpf cs χ) := by
  rw [mem_verts_iff_singleton, mem_verts_iff_singleton, ← map_tgt_mem_cpfP_iff cs χ hirr,
    Finset.map_singleton]
  rfl

theorem pelt_target (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (g : ∀ j, ((targetPres cs χ hirr).Q j).G) :
    pelt (targetPres cs χ hirr) g = g (⟨0, Nat.one_pos⟩ : Fin (targetPres cs χ hirr).r) := by
  show (List.ofFn fun j : Fin 1 => (MonoidHom.id W) (g j)).prod = g ⟨0, Nat.one_pos⟩
  simp [List.ofFn_succ]
  rfl

theorem dact_one_apply {B' : Type} (v : CPFVtx B') : dact (1 : Equiv.Perm B') v = v := by
  simp only [dact, Equiv.Perm.coe_one, Finsupp.mapDomain_id]

theorem isSimpAut_target (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (F : F16.Refl) (w : W) (hsa : IsSimpAut (cpf cs χ) (Fx χ F)) :
    IsSimpAut (cpfP (targetPres cs χ hirr)) (targetT χ hirr F w) := by
  have h1 : IsSimpAut (cpf cs χ) (Tmap χ F w) := isSimpAut_comp _ _ _ hsa (isSimpAut_act cs χ w)
  exact isSimpAut_of_equiv _ _ (tgtEquiv cs χ hirr) _ _ (map_tgt_mem_cpfP_iff cs χ hirr)
    (fun _ _ => rfl) h1

end Target

section Pres

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `M a b = 2` makes `s_a` and `s_b` commute. -/
theorem simple_commute_of_two (cs : CoxeterSystem M W) {a b : B} (h : M a b = 2) :
    Commute (cs.simple a) (cs.simple b) := by
  have h2 := cs.simple_mul_simple_pow a b
  rw [h, pow_two] at h2
  show cs.simple a * cs.simple b = cs.simple b * cs.simple a
  calc cs.simple a * cs.simple b = (cs.simple a * cs.simple b)⁻¹ := eq_inv_of_mul_eq_one_left h2
    _ = cs.simple b * cs.simple a := by rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]

/-- (commute) The factors of a presentation commute elementwise ((gen) + (cross)). -/
theorem iota_commute (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B))
    (pres : ParaPres B W) (h : IsParaPres cs χ σ pres) {j k : Fin pres.r} (hjk : j ≠ k)
    (x : (pres.Q j).G) (x' : (pres.Q k).G) : Commute (pres.iota j x) (pres.iota k x') := by
  obtain ⟨hgen, -, -, -, hcross, -, -⟩ := h
  have hss : ∀ i i', Commute (pres.iota j ((pres.Q j).cs.simple i))
      (pres.iota k ((pres.Q k).cs.simple i')) := by
    intro i i'
    rw [hgen, hgen]
    exact (simple_commute_of_two cs (hcross j k i i' hjk)).conj pres.y
  have h1 : ∀ i (x' : (pres.Q k).G),
      Commute (pres.iota j ((pres.Q j).cs.simple i)) (pres.iota k x') := by
    intro i x'
    induction x' using (pres.Q k).cs.simple_induction_left with
    | one =>
      rw [map_one]
      exact Commute.one_right _
    | mul_simple_left w i' hw =>
      rw [map_mul]
      exact (hss i i').mul_right hw
  induction x using (pres.Q j).cs.simple_induction_left with
  | one =>
    rw [map_one]
    exact Commute.one_left _
  | mul_simple_left w i hw =>
    rw [map_mul]
    exact (h1 i x').mul_left hw

/-- `pelt` is the `noncommPiCoprod` of the factor maps (a list product in the order of `Fin r`). -/
theorem pelt_eq_noncommPiCoprod (pres : ParaPres B W)
    (hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y))
    (g : ∀ j, (pres.Q j).G) : pelt pres g = MonoidHom.noncommPiCoprod pres.iota hcomm g := by
  rw [MonoidHom.noncommPiCoprod_apply]
  have key : ∀ (m : Multiset W) (l : List W) (_ : m = ↑l) (hm), m.noncommProd hm = l.prod := by
    rintro _ l rfl hm
    exact Multiset.noncommProd_coe l hm
  exact (key _ _ (Fin.univ_val_map _) _).symm

/-- The range of the factor product is `y W_J y⁻¹` ((gen); `J = ⋃_j e_j(B_j)`). -/
theorem range_noncommPiCoprod (cs : CoxeterSystem M W) (pres : ParaPres B W)
    (hgen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = pres.y * cs.simple (pres.e j i) * pres.y⁻¹)
    (hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y)) :
    (MonoidHom.noncommPiCoprod pres.iota hcomm).range =
      (F16.parabolic cs (⋃ j, Set.range (pres.e j))).map (MulAut.conj pres.y).toMonoidHom := by
  apply le_antisymm
  · rw [MonoidHom.noncommPiCoprod_range]
    refine iSup_le fun j => ?_
    intro z hz
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hz
    clear hz
    induction x using (pres.Q j).cs.simple_induction_left with
    | one =>
      rw [map_one]
      exact Subgroup.one_mem _
    | mul_simple_left w i hw =>
      rw [map_mul, hgen]
      refine Subgroup.mul_mem _ (Subgroup.mem_map.mpr ⟨cs.simple (pres.e j i),
        Glue.simple_mem_parabolic cs (Set.mem_iUnion.mpr ⟨j, i, rfl⟩), ?_⟩) hw
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  · rw [Subgroup.map_le_iff_le_comap, Glue.parabolic_le_iff]
    intro b hb
    obtain ⟨j, i, rfl⟩ := Set.mem_iUnion.mp hb
    rw [Subgroup.mem_comap]
    refine MonoidHom.mem_range.mpr ⟨Pi.mulSingle j ((pres.Q j).cs.simple i), ?_⟩
    rw [MonoidHom.noncommPiCoprod_mulSingle, hgen]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- The generator of the factor `j` at `i`, as a tuple. -/
noncomputable def genTuple (pres : ParaPres B W) (p : Σ j, (pres.Q j).B) : ∀ j, (pres.Q j).G :=
  Pi.mulSingle p.1 ((pres.Q p.1).cs.simple p.2)

theorem genTuple_mk (pres : ParaPres B W) (j : Fin pres.r) (i : (pres.Q j).B) :
    genTuple pres ⟨j, i⟩ = Pi.mulSingle j ((pres.Q j).cs.simple i) := rfl

/-- Every `k ∈ J = ⋃_j e_j(B_j)` comes from a factor index. -/
theorem exists_idx (pres : ParaPres B W) (k : (⋃ j, Set.range (pres.e j) : Set B)) :
    ∃ p : Σ j, (pres.Q j).B, pres.e p.1 p.2 = k.1 := by
  obtain ⟨j, i, hi⟩ := Set.mem_iUnion.mp k.2
  exact ⟨⟨j, i⟩, hi⟩

/-- A chosen factor index of `k ∈ J`. -/
noncomputable def idxOf (pres : ParaPres B W) (k : (⋃ j, Set.range (pres.e j) : Set B)) :
    Σ j, (pres.Q j).B :=
  (exists_idx pres k).choose

theorem idxOf_spec (pres : ParaPres B W) (k : (⋃ j, Set.range (pres.e j) : Set B)) :
    pres.e (idxOf pres k).1 (idxOf pres k).2 = k.1 :=
  (exists_idx pres k).choose_spec

/-- The generator tuples satisfy the Coxeter relations of `M` along `(j, i) ↦ e j i` ((mat), (cross)). -/
theorem genTuple_rel (pres : ParaPres B W)
    (hmat : ∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i'))
    (hcross : ∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2)
    (p p' : Σ j, (pres.Q j).B) :
    (genTuple pres p * genTuple pres p') ^ M (pres.e p.1 p.2) (pres.e p'.1 p'.2) = 1 := by
  obtain ⟨j, i⟩ := p
  obtain ⟨j', i'⟩ := p'
  rw [genTuple_mk, genTuple_mk]
  by_cases hjj : j = j'
  · subst hjj
    rw [← Pi.mulSingle_mul, ← Pi.mulSingle_pow, ← hmat j i i', (pres.Q j).cs.simple_mul_simple_pow,
      Pi.mulSingle_one]
  · rw [hcross j j' i i' hjj, (Pi.mulSingle_commute hjj _ _).mul_pow, ← Pi.mulSingle_pow,
      ← Pi.mulSingle_pow, CoxeterSystem.simple_sq, CoxeterSystem.simple_sq, Pi.mulSingle_one,
      Pi.mulSingle_one, mul_one]

/-- (injective) The factor product is injective: -/
theorem noncommPiCoprod_injective (cs : CoxeterSystem M W) (pres : ParaPres B W)
    (hgen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = pres.y * cs.simple (pres.e j i) * pres.y⁻¹)
    (hmat : ∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i'))
    (hinj : Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2))
    (hcross : ∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2)
    (hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y)) :
    Function.Injective (MonoidHom.noncommPiCoprod pres.iota hcomm) := by
  set K : Set B := ⋃ j, Set.range (pres.e j) with hK
  set Φ := MonoidHom.noncommPiCoprod pres.iota hcomm with hΦ
  obtain ⟨cs', hsimple, -⟩ := F13.Para.parabolicCoxeter_fact cs K
  have idx_eq : ∀ (j : Fin pres.r) (i : (pres.Q j).B) (k : K), pres.e j i = k.1 →
      idxOf pres k = ⟨j, i⟩ := fun j i k hk => hinj ((idxOf_spec pres k).trans hk.symm)
  have hf : (F13.restrictMatrix M K).IsLiftable fun k => genTuple pres (idxOf pres k) := by
    intro k k'
    show (genTuple pres (idxOf pres k) * genTuple pres (idxOf pres k')) ^ M k.1 k'.1 = 1
    rw [← idxOf_spec pres k, ← idxOf_spec pres k']
    exact genTuple_rel pres hmat hcross _ _
  set Ψ := cs'.lift ⟨_, hf⟩ with hΨ
  have hmemP : ∀ g, (MulAut.conj pres.y⁻¹).toMonoidHom (Φ g) ∈ F13.parabolic cs K := by
    intro g
    have hg : Φ g ∈ Φ.range := MonoidHom.mem_range.mpr ⟨g, rfl⟩
    rw [hΦ, range_noncommPiCoprod cs pres hgen hcomm] at hg
    obtain ⟨v, hv, hvg⟩ := Subgroup.mem_map.mp hg
    have hv' : (MulAut.conj pres.y⁻¹).toMonoidHom (Φ g) = v := by
      rw [← hvg]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group
    rw [hv']
    exact hv
  set Φ' := MonoidHom.codRestrict ((MulAut.conj pres.y⁻¹).toMonoidHom.comp Φ) (F13.parabolic cs K)
    hmemP with hΦ'
  have hcomp : Ψ.comp Φ' = MonoidHom.id _ := by
    apply MonoidHom.pi_ext
    intro j x
    have hj : (Ψ.comp Φ').comp (MonoidHom.mulSingle (fun j => (pres.Q j).G) j) =
        MonoidHom.mulSingle (fun j => (pres.Q j).G) j := by
      apply (pres.Q j).cs.ext_simple
      intro i
      have hk : pres.e j i ∈ K := Set.mem_iUnion.mpr ⟨j, i, rfl⟩
      have h1 : Φ' (Pi.mulSingle j ((pres.Q j).cs.simple i)) = cs'.simple ⟨pres.e j i, hk⟩ := by
        apply Subtype.ext
        rw [hsimple]
        show (MulAut.conj pres.y⁻¹).toMonoidHom (Φ (Pi.mulSingle j ((pres.Q j).cs.simple i))) =
          cs.simple (pres.e j i)
        rw [hΦ, MonoidHom.noncommPiCoprod_mulSingle, hgen]
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
        group
      show Ψ (Φ' (Pi.mulSingle j ((pres.Q j).cs.simple i))) = Pi.mulSingle j ((pres.Q j).cs.simple i)
      rw [h1, hΨ, CoxeterSystem.lift_apply_simple]
      show genTuple pres (idxOf pres ⟨pres.e j i, hk⟩) = genTuple pres ⟨j, i⟩
      rw [idx_eq j i ⟨pres.e j i, hk⟩ rfl]
    exact DFunLike.congr_fun hj x
  intro g g' hgg
  have h1 : Φ' g = Φ' g' := Subtype.ext (by
    show (MulAut.conj pres.y⁻¹).toMonoidHom (Φ g) = (MulAut.conj pres.y⁻¹).toMonoidHom (Φ g')
    rw [hgg])
  calc g = (Ψ.comp Φ') g := (DFunLike.congr_fun hcomp g).symm
    _ = Ψ (Φ' g) := rfl
    _ = Ψ (Φ' g') := by rw [h1]
    _ = (Ψ.comp Φ') g' := rfl
    _ = g' := DFunLike.congr_fun hcomp g'

end Pres

section Split

/-- Every face of a complex is a set of vertices. -/
theorem subset_verts_of_mem {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    ∀ s ∈ X, s ⊆ verts X := by
  intro s hs v hv
  exact (mem_verts_iff_singleton X v).2 (hX.2 s hs {v} (Finset.singleton_subset_iff.2 hv))

/-- Membership in the restriction `resV X` of a complex: move the face back to `V`. -/
theorem mem_resV_iff {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X)
    (s : Finset {v // v ∈ verts X}) :
    s ∈ resV X ↔ s.map (Function.Embedding.subtype _) ∈ X := by
  unfold resV
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [Finset.subtype_map_of_mem (fun x hx => subset_verts_of_mem X hX t ht hx)]
  · intro h
    refine ⟨_, h, ?_⟩
    ext x
    simp [Finset.mem_subtype]

/-- A filter of a complex by a property of all vertices of a face is a complex. -/
theorem isComplex_filter_forall {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X)
    (Q : V → Prop) [DecidablePred Q] : IsComplex (X.filter fun s => ∀ v ∈ s, Q v) := by
  refine ⟨Finset.mem_filter.mpr ⟨hX.1, fun v hv => absurd hv (Finset.notMem_empty v)⟩, ?_⟩
  intro s hs t hts
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hX.2 s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩

/-- A family of faces with a nonempty member is not `{∅}`. -/
theorem ne_singleton_empty_of_mem {α : Type*} {X : Finset (Finset α)} {s : Finset α} (hs : s ∈ X)
    (hne : s.Nonempty) : X ≠ {∅} := by
  rintro rfl
  rw [Finset.mem_singleton] at hs
  exact hne.ne_empty hs

/-- Join-irreducibility moves along a simplicial isomorphism. -/
theorem joinIrreducible_of_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V']
    (X : Finset (Finset V)) (X' : Finset (Finset V')) (hJ : JoinIrreducible X) (h : SimpIso X X') :
    JoinIrreducible X' := by
  refine ⟨(Glue.simpIso_isComplex X X' h).mp hJ.1, ?_⟩
  intro W W' _ _ _ _ Y Z hY hZ hY0 hZ0 h'
  exact hJ.2 W W' Y Z hY hZ hY0 hZ0 (Glue.simpIso_trans X X' _ h h')

variable {V : Type}

/-- The split of the vertices by a predicate `P`: `v ↦ inl v` if `P v`, else `inr v`. -/
def splitFun (P : V → Prop) [DecidablePred P] (v : V) : V ⊕ₗ V :=
  if P v then toLex (Sum.inl v) else toLex (Sum.inr v)

theorem splitFun_injective (P : V → Prop) [DecidablePred P] : Function.Injective (splitFun P) := by
  intro a b h
  unfold splitFun at h
  by_cases ha : P a <;> by_cases hb : P b <;> simp [ha, hb] at h <;> exact h

/-- The split as an embedding `V ↪ V ⊕ₗ V`. -/
def splitEmb (P : V → Prop) [DecidablePred P] : V ↪ V ⊕ₗ V :=
  ⟨splitFun P, splitFun_injective P⟩

theorem splitEmb_of_pos (P : V → Prop) [DecidablePred P] {v : V} (h : P v) :
    splitEmb P v = toLex (Sum.inl v) := by
  show splitFun P v = _
  unfold splitFun
  simp [h]

theorem splitEmb_of_neg (P : V → Prop) [DecidablePred P] {v : V} (h : ¬ P v) :
    splitEmb P v = toLex (Sum.inr v) := by
  show splitFun P v = _
  unfold splitFun
  simp [h]

theorem inl_mem_joinFace' {V' : Type} (s : Finset V) (t : Finset V') (a : V) :
    toLex (Sum.inl a : V ⊕ V') ∈ F16.joinFace s t ↔ a ∈ s := by
  unfold F16.joinFace
  rw [Finset.mem_map_equiv]
  exact Finset.inl_mem_disjSum

theorem inr_mem_joinFace' {V' : Type} (s : Finset V') (t : Finset V) (a : V) :
    toLex (Sum.inr a : V' ⊕ V) ∈ F16.joinFace s t ↔ a ∈ t := by
  unfold F16.joinFace
  rw [Finset.mem_map_equiv]
  exact Finset.inr_mem_disjSum

/-- The image of a face under the split is the join face of its two parts. -/
theorem map_splitEmb (P : V → Prop) [DecidablePred P] (s : Finset V) :
    s.map (splitEmb P) = F16.joinFace (s.filter P) (s.filter fun v => ¬ P v) := by
  ext z
  obtain ⟨z, rfl⟩ := toLex.surjective z
  rw [Finset.mem_map]
  rcases z with a | a
  · rw [inl_mem_joinFace', Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hfv⟩
      by_cases hPv : P v
      · rw [splitEmb_of_pos P hPv] at hfv
        obtain rfl : v = a := Sum.inl_injective (toLex.injective hfv)
        exact ⟨hv, hPv⟩
      · rw [splitEmb_of_neg P hPv] at hfv
        exact absurd (toLex.injective hfv) Sum.inr_ne_inl
    · rintro ⟨ha, hPa⟩
      exact ⟨a, ha, splitEmb_of_pos P hPa⟩
  · rw [inr_mem_joinFace', Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hfv⟩
      by_cases hPv : P v
      · rw [splitEmb_of_pos P hPv] at hfv
        exact absurd (toLex.injective hfv) Sum.inl_ne_inr
      · rw [splitEmb_of_neg P hPv] at hfv
        obtain rfl : v = a := Sum.inr_injective (toLex.injective hfv)
        exact ⟨hv, hPv⟩
    · rintro ⟨ha, hPa⟩
      exact ⟨a, ha, splitEmb_of_neg P hPa⟩

/-- For a complex that is closed under gluing its two parts, the split image is the join of the parts. -/
theorem image_map_splitEmb [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) (P : V → Prop) [DecidablePred P]
    (hsplit : ∀ s : Finset V, s.filter P ∈ X → s.filter (fun v => ¬ P v) ∈ X → s ∈ X) :
    X.image (Finset.map (splitEmb P)) =
      F16.join (X.filter fun s => ∀ v ∈ s, P v) (X.filter fun s => ∀ v ∈ s, ¬ P v) := by
  ext u
  unfold F16.join
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s.filter P, s.filter fun v => ¬ P v), ?_, (map_splitEmb P s).symm⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hX.2 s hs _ (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.mp hv).2⟩,
      ⟨hX.2 s hs _ (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.mp hv).2⟩⟩
  · rintro ⟨⟨t1, t2⟩, ht, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at ht
    obtain ⟨⟨ht1, hP1⟩, ⟨ht2, hP2⟩⟩ := ht
    have hf1 : (t1 ∪ t2).filter P = t1 := by
      ext v
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hv | hv, hPv⟩
        · exact hv
        · exact absurd hPv (hP2 v hv)
      · intro hv
        exact ⟨Or.inl hv, hP1 v hv⟩
    have hf2 : (t1 ∪ t2).filter (fun v => ¬ P v) = t2 := by
      ext v
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hv | hv, hPv⟩
        · exact absurd (hP1 v hv) hPv
        · exact hv
      · intro hv
        exact ⟨Or.inr hv, hP2 v hv⟩
    refine ⟨t1 ∪ t2, hsplit _ (by rw [hf1]; exact ht1) (by rw [hf2]; exact ht2), ?_⟩
    rw [map_splitEmb, hf1, hf2]

theorem simpIso_join_of_split [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) (P : V → Prop)
    [DecidablePred P] (hsplit : ∀ s : Finset V, s.filter P ∈ X → s.filter (fun v => ¬ P v) ∈ X → s ∈ X) :
    SimpIso X (F16.join (X.filter fun s => ∀ v ∈ s, P v) (X.filter fun s => ∀ v ∈ s, ¬ P v)) := by
  rw [← image_map_splitEmb X hX P hsplit]
  exact (Glue.simpIso_iff_F11 _ _).mpr (F11.Iso.simpIso_image (splitEmb P) X hX)

end Split

section ResSplit

/-- The gluing criterion moves from a complex to its restriction `resV`. -/
theorem resV_split {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) (P : V → Prop)
    [DecidablePred P]
    (h : ∀ A ⊆ verts X, A.filter P ∈ X → A.filter (fun v => ¬ P v) ∈ X → A ∈ X)
    (s : Finset {v // v ∈ verts X}) (h1 : s.filter (fun x => P x.1) ∈ resV X)
    (h2 : s.filter (fun x => ¬ P x.1) ∈ resV X) : s ∈ resV X := by
  rw [mem_resV_iff X hX] at h1 h2 ⊢
  have hmap : ∀ (Q : V → Prop) [DecidablePred Q],
      (s.filter fun x => Q x.1).map (Function.Embedding.subtype _) =
        (s.map (Function.Embedding.subtype _)).filter Q := by
    intro Q _
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, ⟨hx, hQx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hQx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hQx⟩
      exact ⟨x, ⟨hx, hQx⟩, rfl⟩
  rw [hmap P] at h1
  rw [hmap (fun v => ¬ P v)] at h2
  refine h _ ?_ h1 h2
  intro a ha
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
  exact x.2

/-- Two `π`-pairs through a point `x` with `π (π x) = x` coincide. -/
theorem pair_subset_pair {α : Type*} [DecidableEq α] (π : Equiv.Perm α) {x j j0 : α} (hπ : π (π x) = x)
    (hj : x ∈ ({j, π j} : Finset α)) (hj0 : x ∈ ({j0, π j0} : Finset α)) :
    ({j, π j} : Finset α) ⊆ {j0, π j0} := by
  have key : ∀ k, x ∈ ({k, π k} : Finset α) → ∀ y, y ∈ ({k, π k} : Finset α) ↔ (y = x ∨ y = π x) := by
    intro k hk y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with hk | hk
    · rw [hk]
    · have hk' : π x = k := by
        rw [hk] at hπ ⊢
        exact π.injective hπ
      rw [hk', hk]
      exact or_comm
  intro y hy
  rw [key j0 hj0 y]
  exact (key j hj y).mp hy

end ResSplit

section Step1

variable {B W : Type} [Group W]

theorem cpfP_isComplex (pres : ParaPres B W) : IsComplex (cpfP pres) :=
  JoinApi.joinF_isComplex _ fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi

theorem memberK_isComplex (pres : ParaPres B W) (T : PVtx pres → PVtx pres) :
    IsComplex (memberK pres T) :=
  orbitC_isComplex _ _ (cpfP_isComplex pres)

theorem atom_of_mem_verts (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (A : AtomOf (PVtx pres))
    (hA : A ∈ verts (memberK pres T)) : A.val ∈ atoms (cpfP pres) T := by
  have h : A ∈ verts (orbitC (cpfP pres) T) := hA
  rw [verts_orbitC, Finset.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ha

/-- `π² = 1` on the factor indices met by a face. -/
theorem pi_sq_fibIdx (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (x : Fin pres.r) (hx : x ∈ fibIdx a) : π (π x) = x := by
  unfold fibIdx at hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  have hvV : v ∈ verts (cpfP pres) := subset_verts_of_mem _ (cpfP_isComplex pres) a ha hv
  have hTv : T v ∈ verts (cpfP pres) := hT.1.mapsTo hvV
  have h1 := hA0 _ hTv
  rw [hA0 _ hvV, hA2 _ hvV] at h1
  exact h1.symm

/-- a set of atoms whose
part over `{j0, π j0}` and whose remaining part are faces is a face. -/
theorem memberK_split (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (j0 : Fin pres.r)
    (A : Finset (AtomOf (PVtx pres))) (hA : A ⊆ verts (memberK pres T))
    (h1 : A.filter (fun a => fibIdx a.val ⊆ {j0, π j0}) ∈ memberK pres T)
    (h2 : A.filter (fun a => ¬ fibIdx a.val ⊆ {j0, π j0}) ∈ memberK pres T) :
    A ∈ memberK pres T := by
  have hK := memberK_isComplex pres T
  rw [(PieceA.memberK_orbit_join pres T π g2 hT hA0 hA2).2 A hA]
  intro j
  unfold orbPart
  rw [Finset.mem_filter]
  refine ⟨?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  by_cases hex : ∃ a ∈ A, fibIdx a.val ⊆ {j, π j} ∧ fibIdx a.val ⊆ {j0, π j0}
  · obtain ⟨a, haA, haj, haj0⟩ := hex
    have hat := atom_of_mem_verts pres T a (hA haA)
    obtain ⟨x, hx⟩ : (fibIdx a.val).Nonempty := (atoms_spec _ _ _ hat).2.1.image _
    have hπx : π (π x) = x :=
      pi_sq_fibIdx pres T π g2 hT hA0 hA2 a.val (atoms_spec _ _ _ hat).1 x hx
    have hsub := pair_subset_pair π hπx (haj hx) (haj0 hx)
    refine hK.2 _ h1 _ ?_
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.trans hsub⟩
  · have hex' : ∀ a ∈ A, fibIdx a.val ⊆ {j, π j} → ¬ fibIdx a.val ⊆ {j0, π j0} :=
      fun a ha h1 h2 => hex ⟨a, ha, h1, h2⟩
    refine hK.2 _ h2 _ ?_
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hex' b hb.1 hb.2⟩

theorem step1_general (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (hJI : JoinIrreducible (memberKf pres T)) :
    memberKf pres T = {∅} ∨ ∃ j, SimpIso (memberKf pres T) (orbPart pres T π j) ∧
      JoinIrreducible (orbPart pres T π j) := by
  have hK := memberK_isComplex pres T
  obtain ⟨hXc, hiso, -⟩ := JoinApi.resV_spec (memberK pres T) hK
  by_cases hV : verts (memberK pres T) = ∅
  · left
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hXc.1, fun s _ => Finset.eq_empty_of_forall_notMem fun x _ => ?_⟩
    exact Finset.ne_empty_of_mem x.2 hV
  · right
    obtain ⟨A0, hA0K⟩ := Finset.nonempty_iff_ne_empty.mpr hV
    obtain ⟨j0, hj0⟩ := (PieceA.memberK_orbit_join pres T π g2 hT hA0 hA2).1 A0.val
      (atom_of_mem_verts pres T A0 hA0K)
    refine ⟨j0, ?_⟩
    by_cases hall : ∀ A ∈ verts (memberK pres T), fibIdx A.val ⊆ {j0, π j0}
    · have horb : orbPart pres T π j0 = memberK pres T :=
        Finset.filter_true_of_mem fun A hA a ha => hall a (subset_verts_of_mem _ hK A hA ha)
      rw [horb]
      exact ⟨hiso, joinIrreducible_of_simpIso _ _ hJI hiso⟩
    · exfalso
      obtain ⟨A1, hA1K, hA1⟩ : ∃ A ∈ verts (memberK pres T), ¬ fibIdx A.val ⊆ {j0, π j0} := by
        by_contra hcon
        exact hall fun A hA => Classical.byContradiction fun h => hcon ⟨A, hA, h⟩
      have hsplit := resV_split (memberK pres T) hK (fun a => fibIdx a.val ⊆ {j0, π j0})
        (fun A hA h1 h2 => memberK_split pres T π g2 hT hA0 hA2 j0 A hA h1 h2)
      have hjoin := simpIso_join_of_split (memberKf pres T) hXc
        (fun x => fibIdx x.1.val ⊆ {j0, π j0}) hsplit
      have hY : ({⟨A0, hA0K⟩} : Finset {A // A ∈ verts (memberK pres T)}) ∈
          (memberKf pres T).filter fun s => ∀ x ∈ s, fibIdx x.1.val ⊆ {j0, π j0} := by
        rw [Finset.mem_filter]
        refine ⟨?_, fun x hx => ?_⟩
        · show _ ∈ resV (memberK pres T)
          rw [mem_resV_iff _ hK, Finset.map_singleton]
          exact (mem_verts_iff_singleton _ A0).mp hA0K
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hj0
      have hZ : ({⟨A1, hA1K⟩} : Finset {A // A ∈ verts (memberK pres T)}) ∈
          (memberKf pres T).filter fun s => ∀ x ∈ s, ¬ fibIdx x.1.val ⊆ {j0, π j0} := by
        rw [Finset.mem_filter]
        refine ⟨?_, fun x hx => ?_⟩
        · show _ ∈ resV (memberK pres T)
          rw [mem_resV_iff _ hK, Finset.map_singleton]
          exact (mem_verts_iff_singleton _ A1).mp hA1K
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hA1
      refine hJI.2 _ _ _ _ ?_ ?_ ?_ ?_ hjoin
      · exact isComplex_filter_forall _ hXc _
      · exact isComplex_filter_forall _ hXc _
      · exact ne_singleton_empty_of_mem hY (Finset.singleton_nonempty _)
      · exact ne_singleton_empty_of_mem hZ (Finset.singleton_nonempty _)

end Step1

end Internal

section Exports

theorem isV0Adm_target {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (hT : JVTGT) (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (F : F16.Refl) (w : W) :
    IsV0Adm cs χ ∅ (targetPres cs χ hirr) (targetT χ hirr F w) := by
  obtain ⟨hsa, hcomm, hinv⟩ := hT { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr } F
  have hsa' : IsSimpAut (cpf cs χ) (Fx χ F) := hsa
  have hcomm' : ∀ u : W, ∀ v ∈ verts (cpf cs χ), Fx χ F (act cs u v) = act cs u (Fx χ F v) := hcomm
  have hinv' : ∀ v ∈ verts (cpf cs χ), Fx χ F (Fx χ F v) = v := hinv
  have hrep : ∀ x : PVtx (targetPres cs χ hirr), ∃ v, x = tgtEquiv cs χ hirr v :=
    fun x => ⟨(tgtEquiv cs χ hirr).symm x, ((tgtEquiv cs χ hirr).apply_symm_apply x).symm⟩
  refine ⟨StabApi.isParaPres_target cs χ hirr, isSimpAut_target cs χ hirr F w hsa', 1, w,
    fun _ => (w * w : W), fun _ _ => rfl, ⟨?_, ?_⟩, ?_, fun _ _ _ => rfl, ?_⟩
  ·
    rw [StabApi.stabF_empty, Subgroup.mem_normalizer_iff]
    intro h
    simp
  ·
    intro g g' hg x hx
    obtain ⟨v, rfl⟩ := hrep x
    have hv : v ∈ verts (cpf cs χ) := (tgt_mem_verts_iff cs χ hirr v).mp hx
    rw [pelt_target, pelt_target] at hg
    have key : ∀ a b : W, b = w * a * w⁻¹ →
        Fx χ F (act cs w (act cs a v)) = act cs b (Fx χ F (act cs w v)) := by
      intro a b hab
      rw [← hcomm' _ _ (act_mem_verts cs χ w v hv), act_act, act_act, hab, inv_mul_cancel_right]
    exact congrArg (tgtEquiv cs χ hirr) (key _ _ hg)
  ·
    intro x hx
    obtain ⟨v, rfl⟩ := hrep x
    have hv : v ∈ verts (cpf cs χ) := (tgt_mem_verts_iff cs χ hirr v).mp hx
    have hwv := act_mem_verts cs χ w v hv
    show tgtEquiv cs χ hirr (Fx χ F (act cs w (Fx χ F (act cs w v)))) =
      tgtEquiv cs χ hirr (act cs (w * w) v)
    rw [← hcomm' _ _ hwv, hinv' _ (act_mem_verts cs χ w _ hwv), act_act]
  ·
    intro j _
    refine ⟨some F, w, 1, 1, ⟨fun _ _ => rfl, fun _ => rfl⟩, mul_one 1, Subgroup.one_mem _,
      fun i => ?_, fun v _ => ?_⟩
    · rw [one_mul, inv_one, mul_one]
      rfl
    · have h1 : ∀ v' : CPFVtx B,
          pieceT ((targetPres cs χ hirr).Q j) (some F) w 1 v' = Tmap χ F w v' := by
        intro v'
        show Fx χ F (act cs w (dact (1 : Equiv.Perm B) v')) = Fx χ F (act cs w v')
        rw [dact_one_apply]
      rw [h1 v]
      rfl

theorem joinIrreducible_member (i : AIdx) (π : Equiv.Perm (Fin i.idx.pres.r))
    (g2 : ∀ j, (i.idx.pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP i.idx.pres), (ofLex (i.idx.T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP i.idx.pres), i.idx.T (i.idx.T v) = pact i.idx.pres g2 v)
    (hJI : JoinIrreducible (AX i)) :
    AX i = {∅} ∨ ∃ j, SimpIso (AX i) (orbPart i.idx.pres i.idx.T π j) ∧
      JoinIrreducible (orbPart i.idx.pres i.idx.T π j) := by
  exact step1_general i.idx.pres i.idx.T π g2 i.idx.adm.2.1 hA0 hA2 hJI

/-- x P_r": for a presentation, `pelt` is injective on tuples and
its range is `Stab_W(σ)` (`P` is the internal direct product of the `iota j (P_j)`). -/
theorem pelt_injective_range {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (h : IsParaPres cs χ σ pres) :
    Function.Injective (pelt pres) ∧ Set.range (pelt pres) = (stabF cs σ : Set W) := by
  have hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y) :=
    fun j k hjk x x' => iota_commute cs χ σ pres h hjk x x'
  obtain ⟨hgen, hmat, -, hinj, hcross, -, hstab⟩ := h
  have hpe : pelt pres = MonoidHom.noncommPiCoprod pres.iota hcomm :=
    funext (pelt_eq_noncommPiCoprod pres hcomm)
  rw [hpe]
  refine ⟨noncommPiCoprod_injective cs pres hgen hmat hinj hcross hcomm, ?_⟩
  rw [← MonoidHom.coe_range, range_noncommPiCoprod cs pres hgen hcomm, hstab]

end Exports

end OptApi

end F18
