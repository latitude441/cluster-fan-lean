/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Batteries.Tactic.OpenPrivate
import Library.StepsL3s.L3split

open private shift parabolic_presentation22 pair_atom3 sheetVertex3_pt lam_partner3 rootFace3 projection3_form projection3_pairing span_card_le3 nnRootCone3 nnRootCone3_mem nnRootCone3_extend nnRootCone3_sum support_subset_of_cone3 chamber_simple_pair4 chamber_coord_pair4 head_simple_nonneg4 expandSimple4 embedR4 positive_embed4 embedInv4 inverted_root_lifts4 extends_max4 form4 lam_ext4 lamLin4 gamma_sub4 simple_decomp4 wtC17 chamber_simple_pair_c17 chamber_cover_c17 support_subset_c17 wtLinC17 shiftC17 sig5_weight rayPair5 pairSign5 interiorSigns5 lexPositive5 chamberPair5 chamberRay5 chamberRayPair5 chamberRayMem5 chamberPairSimple5 chamberClusterCard5 chamberConePositiveRay5 simpleActCoord5 halfTranspose5 halfFace5 from Library.StepsL3s.L3split
open private HXRF.U22tAux.vec_mul HXRF.U22tAux.vertex_formula HXRF.U22tAux.vec_inv HXRF.U22tAux.untwisted_twice HXRF.U22tAux.fixed_conj HXRF.U22tAux.joint_chart HXRF.U22tAux.orbit_of_fixed_singletons from Library.StepsL3s.L3split
open private vec in HXRF.U22tAux.vec_mul
open private negLabel in HXRF.U22tAux.vertex_formula
private alias vec_mul := HXRF.U22tAux.vec_mul
private alias vec_inv := HXRF.U22tAux.vec_inv
private alias untwisted_twice := HXRF.U22tAux.untwisted_twice
private alias fixed_conj := HXRF.U22tAux.fixed_conj
private alias vertex_formula := HXRF.U22tAux.vertex_formula
private alias joint_chart := HXRF.U22tAux.joint_chart
private alias orbit_of_fixed_singletons := HXRF.U22tAux.orbit_of_fixed_singletons

namespace LSCAMBK

open HXRF HXRF.U22tAux

section Kit

variable {B G : Type} [Group G] {M : CoxeterMatrix B}

/-- an equivalence relation compatible with meets and joins. -/
def IsWeakCongr (cs : CoxeterSystem M G) (Θ : G → G → Prop) : Prop :=
  Equivalence Θ ∧
    (∀ a b c d e f, Θ a b → Θ c d → isGlb4 (weakLe4 cs) a c e → isGlb4 (weakLe4 cs) b d f → Θ e f) ∧
    (∀ a b c d e f, Θ a b → Θ c d → isLub4 (weakLe4 cs) a c e → isLub4 (weakLe4 cs) b d f → Θ e f)

/-- The closed chamber `w D_0 = {y : (w α_i, y) ≥ 0 for every i}` in `V = B →₀ ℝ`. -/
def chamber (cs : CoxeterSystem M G) (w : G) : Set (B →₀ ℝ) :=
  {y | ∀ i : B, 0 ≤ F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) y}

/-- `y = x s`, `s` simple, `ℓ(x) < ℓ(y)`. -/
def IsCover (cs : CoxeterSystem M G) (x y : G) : Prop :=
  ∃ s : B, y = x * cs.simple s ∧ cs.length x < cs.length y

/-- The common facet `x D_0 ∩ y D_0` of a cover. -/
def coverFacet (cs : CoxeterSystem M G) (x y : G) : Set (B →₀ ℝ) :=
  chamber cs x ∩ chamber cs y

/-- The hyperplane `H_β = {y : (β, y) = 0}`. -/
def hyp (M : CoxeterMatrix B) (β : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {y | F16.CoxeterMatrix.geometricForm M β y = 0}

/-- a positive root in `span(β, γ)` that is not `p a + q b`
with `p, q > 0` for positive roots `a, b ≠ δ` in `span(β, γ)` (the two simple roots of `Φ⁺ ∩ span(β, γ)`). -/
def IsBasic2 (cs : CoxeterSystem M G) (β γ δ : B →₀ ℝ) : Prop :=
  δ ∈ F16.positiveRoots cs ∧ δ ∈ Submodule.span ℝ ({β, γ} : Set (B →₀ ℝ)) ∧
    ¬ ∃ a b : B →₀ ℝ, a ∈ F16.positiveRoots cs ∧ b ∈ F16.positiveRoots cs ∧
      a ∈ Submodule.span ℝ ({β, γ} : Set (B →₀ ℝ)) ∧ b ∈ Submodule.span ℝ ({β, γ} : Set (B →₀ ℝ)) ∧
      a ≠ δ ∧ b ≠ δ ∧ ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ δ = p • a + q • b

/-- `H_β` is CUT along `H_γ`: `β ≠ γ` positive roots, `γ` basic and `β` not basic in their rank-two subsystem. -/
def Cuts (cs : CoxeterSystem M G) (β γ : B →₀ ℝ) : Prop :=
  β ∈ F16.positiveRoots cs ∧ γ ∈ F16.positiveRoots cs ∧ β ≠ γ ∧ IsBasic2 cs β γ γ ∧ ¬ IsBasic2 cs β γ β

/-- for a point `p ∈ H_β` on no cutting hyperplane, `S` is the set of `y ∈ H_β` weakly on
the side of `p` of every cutting hyperplane (the closure of the connected component of `p` in `H_β` minus its cuts). -/
def IsShard (cs : CoxeterSystem M G) (β : B →₀ ℝ) (S : Set (B →₀ ℝ)) : Prop :=
  β ∈ F16.positiveRoots cs ∧ ∃ p : B →₀ ℝ, p ∈ hyp M β ∧
    (∀ γ, Cuts cs β γ → F16.CoxeterMatrix.geometricForm M γ p ≠ 0) ∧
    S = {y | y ∈ hyp M β ∧ ∀ γ, Cuts cs β γ →
      0 ≤ F16.CoxeterMatrix.geometricForm M γ p * F16.CoxeterMatrix.geometricForm M γ y}

/-- The facet of the cover `x ⋖ y` lies in the shard `S` of `H_β`. -/
def CoverInShard (cs : CoxeterSystem M G) (x y : G) (β : B →₀ ℝ) (S : Set (B →₀ ℝ)) : Prop :=
  IsCover cs x y ∧ IsShard cs β S ∧ coverFacet cs x y ⊆ S

/-- some cover whose facet lies in `S` is contracted by `Θ`. -/
def Removed (cs : CoxeterSystem M G) (Θ : G → G → Prop) (β : B →₀ ℝ) (S : Set (B →₀ ℝ)) : Prop :=
  ∃ x y : G, CoverInShard cs x y β S ∧ Θ x y

/-- The cone of the `Θ`-class of `w`: the union of the closed chambers `z D_0`, `z ≡ w`. -/
def classCone (cs : CoxeterSystem M G) (Θ : G → G → Prop) (w : G) : Set (B →₀ ℝ) :=
  {v | ∃ z : G, Θ w z ∧ v ∈ chamber cs z}

end Kit

/-- N. Reading, Noncrossing partitions and the shard intersection order, J. Algebraic Combin. 33
(2011) 483-530, Proposition 6.6, second assertion; a named Prop, never an axiom: for every lattice congruence `Θ` of the
weak order of a finite Coxeter group, two covers whose facets lie in the same shard are both contracted or both not. -/
def SHARDCONTR : Prop :=
  ∀ (B G : Type) [Fintype B] [Group G] [Finite G] (M : CoxeterMatrix B) (cs : CoxeterSystem M G)
    (Θ : G → G → Prop), IsWeakCongr cs Θ →
    ∀ (β : B →₀ ℝ) (S : Set (B →₀ ℝ)) (x y x' y' : G),
      CoverInShard cs x y β S → CoverInShard cs x' y' β S → (Θ x y ↔ Θ x' y')

/-- N. Reading, same paper, Proposition 8.15, for the bipartite Coxeter element `c' = c_w c_b`
whose congruence is `cambrianRel4`; a named Prop, never an axiom: every reflecting hyperplane `H_β` contains exactly
one shard not removed by the Cambrian congruence. -/
def SHARDONE : Prop :=
  ∀ (B G : Type) [Fintype B] [Group G] [Finite G] (M : CoxeterMatrix B) (cs : CoxeterSystem M G)
    (χ : F16.Bicolouring cs) (β : B →₀ ℝ), β ∈ F16.positiveRoots cs →
      ∃! S : Set (B →₀ ℝ), IsShard cs β S ∧ ¬ Removed cs (cambrianRel4 cs χ) β S

/--  (1) `cambrianRel4` is a lattice congruence of the weak order;
(3) `cambrianRegion4 cs χ w` is the set of `a` whose point `c_w x_a` lies in `classCone cs (cambrianRel4 cs χ) w`. -/
def UNIT_CAMBK : Prop :=
  (∀ (B G : Type) [Group G] (M : CoxeterMatrix B) (cs : CoxeterSystem M G) (χ : F16.Bicolouring cs),
      IsWeakCongr cs (cambrianRel4 cs χ)) ∧
  (∀ (B G : Type) [Fintype B] [Group G] (M : CoxeterMatrix B) (cs : CoxeterSystem M G)
      (χ : F16.Bicolouring cs) (w : G) (a : B →₀ ℝ),
      rootChamber4 cs χ w a ↔
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ a) ∈ chamber cs w) ∧
  (∀ (B G : Type) [Fintype B] [Group G] (M : CoxeterMatrix B) (cs : CoxeterSystem M G)
      (χ : F16.Bicolouring cs) (w : G) (a : B →₀ ℝ),
      a ∈ cambrianRegion4 cs χ w ↔
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ a) ∈
          classCone cs (cambrianRel4 cs χ) w)

end LSCAMBK

namespace HXCAMBKAux

end HXCAMBKAux

theorem LSCAMBK.unitProof_CAMBK : LSCAMBK.UNIT_CAMBK := by
  refine ⟨?_, ?_, ?_⟩
  · intro B G _ M cs χ
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun x => .refl x, fun h => .symm h, fun h k => .trans h k⟩
    · intro a b c d e f hab hcd he hf
      exact .meet hab hcd he hf
    · intro a b c d e f hab hcd he hf
      exact .join hab hcd he hf
  · intro B G _ _ M cs χ w a
    exact Iff.rfl
  · intro B G _ _ M cs χ w a
    exact Iff.rfl

namespace LSTOPK

open F1

/-- The geometric realisation `|Δ| ⊆ (V → ℝ)`: -/
def realize {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) : Set (V → ℝ) :=
  ⋃ s ∈ Δ, convexHull ℝ ((fun v : V => (Pi.single v (1 : ℝ) : V → ℝ)) '' (↑s : Set V))

/-- topological invariance of simplicial homology and of dimension, J. R. Munkres, Elements of
Algebraic Topology, Addison-Wesley 1984, section 18 (homology) [theorem numbers to be confirmed from the text]; a named
Prop, never an axiom: finite complexes with homeomorphic realisations have isomorphic reduced homology over `ℤ` in every
degree and equal dimension. -/
def TOPINV : Prop :=
  ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    IsComplex X → IsComplex Y → Nonempty (realize X ≃ₜ realize Y) →
      (∀ n : ℤ, Nonempty (homology X n ≃+ homology Y n)) ∧ dim X = dim Y

/-- the complex `{∅}` has empty realisation, and the
one-vertex complex `{∅, {v}}` realises to the single point `e_v`. -/
def UNIT_TOPK : Prop :=
  (∀ (V : Type) [LinearOrder V], realize ({∅} : Finset (Finset V)) = ∅) ∧
  (∀ (V : Type) [LinearOrder V] (v : V),
      realize ({∅, {v}} : Finset (Finset V)) = {(Pi.single v (1 : ℝ) : V → ℝ)})

end LSTOPK

namespace LSLD7

/-- FirstGood relative to R_Ext and the four cited inputs. -/
def UNIT_LD7 : Prop :=
  HXRF.R_Ext → LSCAMBK.SHARDCONTR → LSCAMBK.SHARDONE → HXRF.U22tAux.CambrianChamberFan4 → LSTOPK.TOPINV →
    HXRF.FirstGood

end LSLD7

namespace HXLD7Aux

open F1 F16 F18 HXT486 HXRF HXRF.U22tAux LSCAMBK

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Parabolic

variable (Q : CoxFactor) (L : Finset Q.B) {H : Type} [Group H] [Finite H]
  {N : CoxeterMatrix (↥L)} (s : CoxeterSystem N H) (χ : Bicolouring s)
  (ι : H →* Q.G) (hM : ∀ i j : ↥L, N i j = Q.M i.val j.val)
  (hs : ∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val)
  (hc : ∀ i : ↥L, χ.colour i = Q.chi.colour i.val)

local notation "emb" => Finsupp.lmapDomain ℝ ℝ (Subtype.val : L → Q.B)
local notation "A" => F16.CoxeterMatrix.geometricForm Q.M
local notation "P" => F16.CoxeterMatrix.geometricForm N
local notation "wt" => fun a => F16.CoxeterSystem.geometricRepresentation s (χ.prod false) (xv χ a)

include χ in
/-- The projection is uniquely determined by its pairings with parabolic vectors. -/
theorem parabolicProjection :
    ∃! π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ), ∀ r y, P r (π y) = A (emb r) y := by
  classical
  have extP {z z' : ↥L →₀ ℝ} (h : ∀ i, P (simpleRoot i) z = P (simpleRoot i) z') : z = z' := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero s
    intro i
    rw [map_sub, h i, sub_self]
  let a (y : Q.B →₀ ℝ) : ↥L →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i =>
    if χ.colour i then 2 * A (simpleRoot i.val) y else -(2 * A (simpleRoot i.val) y)
  let f (y : Q.B →₀ ℝ) := wt (a y)
  have pair (i : ↥L) (y : Q.B →₀ ℝ) : P (simpleRoot i) (f y) = A (simpleRoot i.val) y := by
    rw [show P (simpleRoot i) (f y) = _ from chamber_simple_pair4 s χ (a y) i]
    cases h : χ.colour i <;> simp [a,h] <;> ring
  let π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ) := {
    toFun := f
    map_add' := fun y z => extP (fun i => by rw [pair,map_add,map_add,pair,pair])
    map_smul' := fun c y => extP (fun i => by simp only [pair,map_smul,RingHom.id_apply]) }
  have hp (r : ↥L →₀ ℝ) (y : Q.B →₀ ℝ) : P r (π y) = A (emb r) y := by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc' => simp only [map_add, LinearMap.add_apply, hb, hc']
    | single i c =>
      have he : Finsupp.single i c = c • (simpleRoot i : ↥L →₀ ℝ) := by simp [simpleRoot]
      rw [he,map_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
      exact congrArg (fun t : ℝ => c • t) (by simpa [π,simpleRoot] using pair i y)
  refine ⟨π,hp,?_⟩
  intro g hg
  apply LinearMap.ext
  intro y
  exact extP fun i => (hg (simpleRoot i) y).trans (hp (simpleRoot i) y).symm

include hM hs in
/-- A parabolic rank-two system has exactly the ambient cuts on the same two roots. -/
theorem parabolicCuts (β γ : ↥L →₀ ℝ) :
    Cuts s β γ ↔ Cuts Q.cs (emb β) (emb γ) := by
  classical
  let f := emb
  have hinj : Function.Injective f := Finsupp.mapDomain_injective Subtype.val_injective
  have pos (v : ↥L →₀ ℝ) : v ∈ positiveRoots s ↔ f v ∈ positiveRoots Q.cs := by
    refine ⟨positive_embed4 Q L s ι hM hs,fun hv => ?_⟩
    let I := Finset.univ \ L
    obtain ⟨b,hb,he⟩ := F58.LinkJ0Api.descent_J0 Q.cs I s Subtype.val Subtype.val_injective
      (by simp [I]) hM (f v) hv (fun i hi =>
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨j,rfl⟩
          exact (Finset.mem_sdiff.mp hi).2 j.property))
    exact hinj he ▸ hb
  let K := Submodule.span ℝ ({β,γ} : Set (↥L →₀ ℝ))
  let K' := Submodule.span ℝ ({f β,f γ} : Set (Q.B →₀ ℝ))
  have mapped : K.map f = K' := by simp [K,K',Submodule.map_span,Set.image_insert_eq]
  have mem (v : ↥L →₀ ℝ) : v ∈ K ↔ f v ∈ K' := by
    rw [← mapped]
    exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨w,hw,he⟩ => hinj he ▸ hw⟩
  have basic (δ : ↥L →₀ ℝ) : IsBasic2 s β γ δ ↔ IsBasic2 Q.cs (f β) (f γ) (f δ) := by
    unfold IsBasic2
    refine and_congr (pos δ) (and_congr (mem δ) (not_congr ⟨?_,?_⟩))
    · rintro ⟨a,b,ha,hb,hak,hbk,had,hbd,p,q,hp,hq,he⟩
      exact ⟨f a,f b,(pos a).1 ha,(pos b).1 hb,(mem a).1 hak,(mem b).1 hbk,
        fun h => had (hinj h),fun h => hbd (hinj h),p,q,hp,hq,by rw [he,map_add,map_smul,map_smul]⟩
    · rintro ⟨a,b,ha,hb,hak,hbk,had,hbd,p,q,hp,hq,he⟩
      change a ∈ K' at hak
      change b ∈ K' at hbk
      rw [← mapped] at hak hbk
      obtain ⟨a,haK,rfl⟩ := hak
      obtain ⟨b,hbK,rfl⟩ := hbk
      exact ⟨a,b,(pos a).2 ha,(pos b).2 hb,haK,hbK,fun e => had (congrArg f e),
        fun e => hbd (congrArg f e),p,q,hp,hq,hinj (by simpa only [map_add,map_smul] using he)⟩
  exact and_congr (pos β) (and_congr (pos γ) (and_congr (not_congr hinj.eq_iff.symm)
    (and_congr (basic γ) (not_congr (basic β)))))

include hM hs in
/-- Lemma E. The orthogonal projection of every shard above a parabolic root lies in a parabolic shard. -/
theorem shardProjects (π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ))
    (hπ : ∀ r y, P r (π y) = A (emb r) y) (ρ : ↥L →₀ ℝ) (hρ : ρ ∈ positiveRoots s)
    (S : Set (Q.B →₀ ℝ)) (hS : IsShard Q.cs (emb ρ) S) :
    ∃ D : Set (↥L →₀ ℝ), IsShard s ρ D ∧ Set.MapsTo π S D := by
  obtain ⟨_,p,hp,hgen,rfl⟩ := hS
  refine ⟨_,⟨hρ,π p, (hπ ρ p).trans hp, ?_, rfl⟩,?_⟩
  · intro γ hγ
    rw [hπ]
    exact hgen _ ((parabolicCuts Q L s ι hM hs ρ γ).1 hγ)
  · intro y hy
    refine ⟨(hπ ρ y).trans hy.1,?_⟩
    intro γ hγ
    rw [hπ,hπ]
    exact hy.2 _ ((parabolicCuts Q L s ι hM hs ρ γ).1 hγ)

end Parabolic

/-- Every positive cutting root is supported on the support of the root it cuts. -/
theorem cut_support {B G : Type} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G)
    {β γ : B →₀ ℝ} (h : Cuts cs β γ) {i : B} (hi : β i = 0) : γ i = 0 := by
  classical
  obtain ⟨hβ,hγ,_,_,hn⟩ := h
  have self (v : B →₀ ℝ) (hv : v ∈ positiveRoots cs) :
      F16.CoxeterMatrix.geometricForm M v v = 1 := by
    obtain ⟨⟨g,j,rfl⟩,_⟩ := hv
    exact F16.Glue.geometricForm_root_self cs g j
  by_contra hne
  apply hn
  refine ⟨hβ, Submodule.subset_span (Set.mem_insert _ _), ?_⟩
  rintro ⟨a,b,ha,hb,has,_,had,_,p,q,hp,hq,he⟩
  have hval := DFunLike.congr_fun he i
  simp only [hi,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hval
  have hzero : a i = 0 := by
    have hnq := mul_nonneg hq.le (hb.2 i)
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith : p * a i ≤ 0) hp) (ha.2 i)
  obtain ⟨c,d,hd⟩ := Submodule.mem_span_pair.mp has
  have hv := DFunLike.congr_fun hd i
  simp only [hi,hzero,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,mul_zero,zero_add] at hv
  have hd0 := (mul_eq_zero.mp hv).resolve_right hne
  rw [hd0,zero_smul,add_zero] at hd
  have hnrm := self a ha
  rw [← hd,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,self β hβ] at hnrm
  have hc : c = 1 ∨ c = -1 := by
    apply (mul_eq_zero.mp (show (c-1)*(c+1)=0 by linarith only [hnrm])).imp <;> intro hh <;> linarith
  rcases hc with hc|hc
  · exact had (by simpa [hc] using hd.symm)
  · have heq : a = -β := by simpa [hc] using hd.symm
    apply F16.Glue.root_ne_zero cs hβ.1
    ext k
    have hh := ha.2 k
    rw [heq,Finsupp.neg_apply] at hh
    exact le_antisymm (neg_nonneg.mp hh) (hβ.2 k)

section Walls

variable {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M G)
local notation "actR" => F16.CoxeterSystem.geometricRepresentation cs
local notation "form" => F16.CoxeterMatrix.geometricForm M

private theorem chamberSign (w : G) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    (∀ y ∈ chamber cs w, 0 ≤ form r y) ∨ (∀ y ∈ chamber cs w, form r y ≤ 0) := by
  let b := actR w⁻¹ r
  have he : actR w b = r := F16.Glue.geometricRepresentation_apply_inv_apply cs w r
  have pair (y : B →₀ ℝ) : form r y = ∑ i, b i * form (actR w (simpleRoot i)) y := by
    conv_lhs => rw [← he,← expandSimple4 b,map_sum,map_sum,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rcases (F8.root_nonneg_or_nonpos cs b (F16.Glue.geometricRepresentation_mem_roots cs _ hr)).1 with h|h
  · exact Or.inl fun y hy => pair y ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (h i) (hy i))
  · exact Or.inr fun y hy => pair y ▸ Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hy i))

private theorem facetInMirror (w : G) (i : B) :
    coverFacet cs w (w * cs.simple i) ⊆ hyp M (actR w (simpleRoot i)) := by
  intro y hy
  have h := hy.2 i
  rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot,map_neg,LinearMap.neg_apply] at h
  exact le_antisymm (neg_nonneg.mp h) (hy.1 i)

/-- Every point on a reflecting hyperplane lies in a chamber facet on that hyperplane. -/
theorem mirrorCoveredByFacets {ρ z : B →₀ ℝ} (hρ : ρ ∈ positiveRoots cs) (hz : z ∈ hyp M ρ) :
    ∃ w : G, ∃ i : B, z ∈ coverFacet cs w (w * cs.simple i) ∧
      (actR w (simpleRoot i) = ρ ∨ actR w (simpleRoot i) = -ρ) := by
  classical
  obtain ⟨g,hg⟩ := F8.exists_mem_closedChamber cs z
  let y := actR g z
  let β := actR g ρ
  have hzero : form β y = 0 := (F16.Glue.geometricForm_geometricRepresentation cs g ρ z).trans hz
  have hb : β ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs g hρ.1
  have hb' : ∃ b ∈ positiveRoots cs, (b = β ∨ b = -β) ∧ form b y = 0 := by
    rcases (F8.root_nonneg_or_nonpos cs β hb).1 with h|h
    · exact ⟨β,⟨hb,h⟩,Or.inl rfl,hzero⟩
    · exact ⟨-β,⟨(F8.neg_mem_roots_iff cs β).2 hb,fun i => neg_nonneg.mpr (h i)⟩,Or.inr rfl,
        by rw [map_neg,LinearMap.neg_apply,hzero,neg_zero]⟩
  obtain ⟨b,hbpos,hsign,hby⟩ := hb'
  let J := Finset.univ.filter fun i : B => form (simpleRoot i) y = 0
  have hzJ (i : B) (hi : i ∈ J) := (Finset.mem_filter.mp hi).2
  have outside (i : B) (hi : i ∈ Finset.univ \ J) : b i = 0 := by
    have hsum : (∑ j : B, b j * form (simpleRoot j) y) = 0 := by
      conv_rhs => rw [← hby,← expandSimple4 b,map_sum,LinearMap.sum_apply]
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    have hn (j : B) := mul_nonneg (hbpos.2 j) (hg j)
    have he : b i * form (simpleRoot i) y = 0 :=
      le_antisymm (hsum ▸ Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)) (hn i)
    exact (mul_eq_zero.mp he).resolve_right (fun h =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨H,inst,N,s,ι,hm,hgen,hinj⟩ := F53.EmbApi.restrict_embed cs J
  letI : Finite H := Finite.of_injective ι hinj
  obtain ⟨a,⟨⟨v,i,hv⟩,_⟩,he⟩ := F58.LinkJ0Api.descent_J0 cs (Finset.univ \ J) s Subtype.val
    Subtype.val_injective (by simp) hm b hbpos outside
  have hi : actR (ι v) (simpleRoot i.val) = b := by
    rw [← F49.ProdApiAuxBlock.mapDomain_simpleRoot Subtype.val i,
      F49.BaseApi.transport_apply cs s Subtype.val hm ι hgen,hv,he]
  have hfix : ∀ k : H, actR (ι k) y = y := by
    have hall : (⊤ : Subgroup H) ≤ (F8.CH.fixSubgroup cs y).comap ι := by
      rw [← s.subgroup_closure_range_simple,Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      exact (show actR (ι (s.simple j)) y = y by
        rw [hgen]; exact F8.CH.simple_apply_of_form_eq_zero cs (hzJ _ j.property))
    exact fun k => hall (Subgroup.mem_top k)
  let w := g⁻¹ * ι v
  have hw : actR w y = z := by
    rw [show actR w y = actR g⁻¹ (actR (ι v) y) from F16.Glue.geometricRepresentation_mul_apply ..,
      hfix,F16.Glue.geometricRepresentation_inv_apply_apply]
  have ht : actR (w * cs.simple i.val) y = z := by
    have hjfix : actR (cs.simple i.val) y = y := F8.CH.simple_apply_of_form_eq_zero cs (hzJ _ i.property)
    rw [F16.Glue.geometricRepresentation_mul_apply,hjfix,hw]
  have inch (t : G) (h : actR t y = z) : z ∈ chamber cs t := fun j => by
    rw [← h,F16.Glue.geometricForm_geometricRepresentation]; exact hg j
  refine ⟨w,i.val,⟨inch w hw,inch _ ht⟩,?_⟩
  change actR (g⁻¹ * ι v) _ = ρ ∨ actR (g⁻¹ * ι v) _ = -ρ
  rw [F16.Glue.geometricRepresentation_mul_apply,hi]
  rcases hsign with he'|he'
  · exact Or.inl (he' ▸ F16.Glue.geometricRepresentation_inv_apply_apply cs g ρ)
  · right
    rw [he',map_neg,F16.Glue.geometricRepresentation_inv_apply_apply]

/-- A shard is covered, point by point, by full facets of covers carried by that shard. -/
theorem shardCoveredByFacets {ρ : B →₀ ℝ} {S : Set (B →₀ ℝ)} (hS : IsShard cs ρ S) :
    ∀ y ∈ S, ∃ x z : G, CoverInShard cs x z ρ S ∧ y ∈ coverFacet cs x z := by
  classical
  letI := Fintype.ofFinite G
  intro y hy
  obtain ⟨hρ,p,hp,hpgen,hset⟩ := hS
  have hS' : IsShard cs ρ S := ⟨hρ,p,hp,hpgen,hset⟩
  rw [hset] at hy
  obtain ⟨n,hn,hsh⟩ := shiftC17
    (fun j : G × B => form (actR j.1 (simpleRoot j.2)) y)
    (fun j : G × B => form (actR j.1 (simpleRoot j.2)) p)
  let v := n • y + p
  have hx : v ∈ hyp M ρ := by
    change form ρ (n • y + p) = 0
    rw [map_add,map_smul,show form ρ y = 0 from hy.1,show form ρ p = 0 from hp,smul_zero,zero_add]
  obtain ⟨w,i,hv,hi⟩ := mirrorCoveredByFacets cs hρ hx
  have back (t : G) (ht : v ∈ chamber cs t) : y ∈ chamber cs t := by
    intro j
    exact hsh (t,j) (by simpa [v,map_add,map_smul,smul_eq_mul] using ht j)
  have hyF : y ∈ coverFacet cs w (w*cs.simple i) := ⟨back _ hv.1,back _ hv.2⟩
  have incl : coverFacet cs w (w*cs.simple i) ⊆ S := by
    intro a ha
    rw [hset]
    have hfa := facetInMirror cs w i ha
    change form (actR w (simpleRoot i)) a = 0 at hfa
    refine ⟨?_,?_⟩
    · rcases hi with h|h
      · exact h ▸ hfa
      · rw [h,map_neg,LinearMap.neg_apply] at hfa; exact neg_eq_zero.mp hfa
    · intro γ hγ
      have hmul := hy.2 γ hγ
      have hnz := hpgen γ hγ
      have he : form γ v = n * form γ y + form γ p := by simp [v,smul_eq_mul]
      rcases lt_or_gt_of_ne hnz with hneg|hpos
      · have hle := nonpos_of_mul_nonneg_right hmul hneg
        have hvneg : form γ v < 0 := he ▸ add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hn.le hle) hneg
        have sign := (chamberSign cs w hγ.2.1.1).resolve_left (fun h => hvneg.not_ge (h _ hv.1))
        exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sign _ ha.1)
      · have hle := nonneg_of_mul_nonneg_right hmul hpos
        have hvpos : 0 < form γ v := he ▸ add_pos_of_nonneg_of_pos (mul_nonneg hn.le hle) hpos
        have sign := (chamberSign cs w hγ.2.1.1).resolve_right (fun h => hvpos.not_ge (h _ hv.1))
        exact mul_nonneg hpos.le (sign _ ha.1)
  rcases (cs.length_mul_simple_ne w i).lt_or_gt with h|h
  · exact ⟨w * cs.simple i,w,⟨⟨i,(cs.simple_mul_simple_cancel_right i).symm,h⟩,hS',
      fun _ ha => incl ⟨ha.2,ha.1⟩⟩,hyF.2,hyF.1⟩
  · exact ⟨w,w*cs.simple i,⟨⟨i,rfl,h⟩,hS',incl⟩,hyF⟩

private theorem facetHasShard (w : G) (i : B) (hlen : cs.length w < cs.length (w*cs.simple i)) :
    ∃ S, CoverInShard cs w (w*cs.simple i) (actR w (simpleRoot i)) S := by
  classical
  let ρ := actR w (simpleRoot i)
  have hρ : ρ ∈ positiveRoots cs := ⟨⟨w,i,rfl⟩,F8.nonneg_of_length_lt cs w i hlen⟩
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  let d := ∑ j ∈ Finset.univ.erase i, ω j
  have hd (j : B) : form (simpleRoot j) d = if j = i then 0 else 1 := by
    change form (simpleRoot j) (∑ k ∈ Finset.univ.erase i, ω k) = _
    rw [map_sum]
    simp_rw [show ∀ k, form (simpleRoot j) (ω k) = if j = k then 1 else 0 from fun k => hω k j]
    by_cases h : j = i <;> simp [h]
  let p := actR w d
  have hpair (j : B) : form (actR w (simpleRoot j)) p = if j = i then 0 else 1 :=
    (F16.Glue.geometricForm_geometricRepresentation cs w _ _).trans (hd j)
  have hp : p ∈ hyp M ρ := (hpair i).trans (if_pos rfl)
  have hpC : p ∈ chamber cs w := fun j => by rw [hpair]; split <;> norm_num
  have gen (γ : B →₀ ℝ) (hγ : Cuts cs ρ γ) : form γ p ≠ 0 := by
    intro hz
    let b := actR w⁻¹ γ
    have hback : actR w b = γ := F16.Glue.geometricRepresentation_apply_inv_apply cs w γ
    have hsum : (∑ j ∈ Finset.univ.erase i, b j) = 0 := by
      have hh : form γ p = ∑ j, b j * (if j = i then 0 else 1) := by
        conv_lhs => rw [← hback,← expandSimple4 b,map_sum,map_sum,LinearMap.sum_apply]
        simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hpair]
      rw [hh,← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hz
      simp only [eq_self,ite_true,mul_zero,add_zero] at hz
      calc
        _ = ∑ j ∈ Finset.univ.erase i, b j * (if j=i then (0:ℝ) else 1) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_neg (Finset.mem_erase.mp hj).1,mul_one]
        _ = 0 := hz
    have rootb := F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ hγ.2.1.1
    change b ∈ roots cs at rootb
    have zeros (j : B) (hj : j ≠ i) : b j = 0 := by
      have hmem := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩
      rcases (F8.root_nonneg_or_nonpos cs b rootb).1 with h|h
      · exact le_antisymm (hsum ▸ Finset.single_le_sum (fun k _ => h k) hmem) (h j)
      · have hs : (∑ k ∈ Finset.univ.erase i, -b k) = 0 := by rw [Finset.sum_neg_distrib,hsum,neg_zero]
        have hh : -b j ≤ 0 := hs ▸ Finset.single_le_sum (fun k _ => neg_nonneg.mpr (h k)) hmem
        exact le_antisymm (h j) (neg_nonpos.mp hh)
    have he : b = b i • simpleRoot i := by
      ext j
      by_cases h : j=i
      · subst j; simp [simpleRoot]
      · simp [simpleRoot,Finsupp.single_apply,h,Ne.symm h,zeros j h]
    have prop : γ = b i • ρ := by rw [← hback]; exact (congrArg (actR w) he).trans (map_smul _ _ _)
    have hn : form b b = 1 := by obtain ⟨g,k,hk⟩ := rootb; rw [← hk]; exact F16.Glue.geometricForm_root_self cs g k
    conv_lhs at hn => rw [he,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      F16.Glue.geometricForm_simpleRoot_self,mul_one]
    have hc : b i = 1 ∨ b i = -1 := by
      apply (mul_eq_zero.mp (show (b i-1)*(b i+1)=0 by linarith only [hn])).imp <;> intro h <;> linarith
    rcases hc with h|h
    · exact hγ.2.2.1 (by simpa [h] using prop.symm)
    · have e : γ = -ρ := by simpa [h] using prop
      apply F16.Glue.root_ne_zero cs hρ.1
      ext k
      have hz' := hγ.2.1.2 k
      rw [e,Finsupp.neg_apply] at hz'
      exact le_antisymm (neg_nonneg.mp hz') (hρ.2 k)
  refine ⟨_,⟨i,rfl,hlen⟩,⟨hρ,p,hp,gen,rfl⟩,?_⟩
  intro y hy
  refine ⟨facetInMirror cs w i hy,?_⟩
  intro γ hγ
  rcases chamberSign cs w hγ.2.1.1 with h|h
  · exact mul_nonneg (h _ hpC) (h _ hy.1)
  · exact mul_nonneg_of_nonpos_of_nonpos (h _ hpC) (h _ hy.1)

private theorem chamberInteriorUnique (w z : G) (y : B →₀ ℝ)
    (h : ∀ j, 0 < form (actR w (simpleRoot j)) y) (hz : y ∈ chamber cs z) : w = z := by
  by_contra ne
  have nontriv : w⁻¹*z ≠ 1 := fun he => ne (inv_mul_eq_one.mp he)
  obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one nontriv
  let b := actR (w⁻¹*z) (simpleRoot i)
  have hn : F8.IsNonpos b := F8.nonpos_of_length_gt cs _ i hi
  have r : b ∈ roots cs := ⟨_,i,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, b j < 0 := by
    by_contra! all
    exact F16.Glue.root_ne_zero cs r (Finsupp.ext fun k => le_antisymm (hn k) (all k))
  have he : actR w b = actR z (simpleRoot i) := by
    change actR w (actR (w⁻¹*z) _) = _
    rw [←F16.Glue.geometricRepresentation_mul_apply,mul_inv_cancel_left]
  have pair : form (actR z (simpleRoot i)) y = ∑ k, b k * form (actR w (simpleRoot k)) y := by
    conv_lhs => rw [←he,←expandSimple4 b,map_sum,map_sum,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact (hz i).not_gt (pair ▸ Finset.sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hn k) (h k).le)
    ⟨j,Finset.mem_univ j,mul_neg_of_neg_of_pos hj (h j)⟩)

private theorem weightOnto (χ : Bicolouring cs) (y : B →₀ ℝ) : ∃ p, wtLinC17 cs χ p = y := by
  let p : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i =>
    if χ.colour i then 2 * form (simpleRoot i) y else -(2 * form (simpleRoot i) y)
  refine ⟨p,sub_eq_zero.mp (F58.BaseApi.form_eq_zero cs _ ?_)⟩
  intro i
  change form (simpleRoot i) (wtC17 cs χ p - y) = 0
  rw [map_sub,chamber_simple_pair_c17]
  cases h : χ.colour i <;> simp [p,h] <;> ring

private theorem commonRaysOnWall (χ : Bicolouring cs) {w z : G}
    (adj : IsCover cs w z) (sep : ¬ cambrianRel4 cs χ w z) {ρ : B →₀ ℝ}
    (wall : coverFacet cs w z ⊆ hyp M ρ) {C D : Finset (B →₀ ℝ)}
    (eqC : {v | nnRootCone3 C v} = cambrianRegion4 cs χ w)
    (eqD : {v | nnRootCone3 D v} = cambrianRegion4 cs χ z)
    (a : B →₀ ℝ) (haC : a ∈ C) (haD : a ∈ D) : form ρ (wtLinC17 cs χ a) = 0 := by
  classical
  obtain ⟨i,rfl,_⟩ := adj
  let z := w * cs.simple i
  let wt := wtLinC17 cs χ
  let f (g : G) (k : B) := (form (actR g (simpleRoot k))).comp wt
  have inCone (v : G) (E : Finset (B →₀ ℝ)) (he : {a | nnRootCone3 E a} = cambrianRegion4 cs χ v)
      (a : B →₀ ℝ) (ha : wt a ∈ chamber cs v) : nnRootCone3 E a :=
    (Set.ext_iff.mp he a).2 ⟨v,.refl _,ha⟩
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  let v := ∑ j ∈ Finset.univ.erase i, ω j
  have hval (k : B) : form (simpleRoot k) v = if k=i then 0 else 1 := by
    change form (simpleRoot k) (∑ j ∈ Finset.univ.erase i, ω j) = _
    rw [map_sum]
    simp_rw [show ∀ j, form (simpleRoot k) (ω j) = if k=j then 1 else 0 from fun j => hω j k]
    by_cases h : k=i <;> simp [h]
  have hfix : actR (cs.simple i) v = v := F8.CH.simple_apply_of_form_eq_zero cs ((hval i).trans (if_pos rfl))
  obtain ⟨p,hp⟩ := weightOnto cs χ (actR w v)
  have hpz : wt p = actR z v := hp.trans (by rw [show actR z v = _ from
    F16.Glue.geometricRepresentation_mul_apply cs w (cs.simple i) v,hfix])
  have hw (j : B) : f w j p = if j=i then 0 else 1 := by
    change form (actR w _) (wt p) = _
    rw [show wt p = _ from hp,F16.Glue.geometricForm_geometricRepresentation,hval]
  have hz (j : B) : f z j p = if j=i then 0 else 1 := by
    change form (actR z _) (wt p) = _
    rw [hpz,F16.Glue.geometricForm_geometricRepresentation,hval]
  have hpF : wt p ∈ coverFacet cs w z :=
    ⟨fun j => by change 0 ≤ f w j p; rw [hw]; split <;> norm_num,
     fun j => by change 0 ≤ f z j p; rw [hz]; split <;> norm_num⟩
  let n := 1 + ∑ j, (|f w j a| + |f z j a|)
  let d := n • p + a
  have bound (j : B) : |f w j a| + |f z j a| < n := by
    have hb : |f w j a| + |f z j a| ≤ ∑ k : B, (|f w k a| + |f z k a|) :=
      Finset.single_le_sum (f := fun k : B => |f w k a| + |f z k a|)
        (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    exact lt_of_le_of_lt hb (lt_add_of_pos_left _ zero_lt_one)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have off (j : B) (ne : j ≠ i) : 0 < f w j d ∧ 0 < f z j d := by
    simp only [d,map_add,map_smul,smul_eq_mul,hw,hz,if_neg ne,mul_one]
    constructor <;> linarith [bound j,neg_abs_le (f w j a),neg_abs_le (f z j a),abs_nonneg (f w j a),abs_nonneg (f z j a)]
  have opp : f z i d = -(f w i d) := by
    change form (actR (w*cs.simple i) (simpleRoot i)) (wt d) = _
    rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot,map_neg,LinearMap.neg_apply]
    rfl
  have combine {E : Finset (B →₀ ℝ)} (he : nnRootCone3 E p) (hm : a ∈ E) : nnRootCone3 E d := by
    obtain ⟨c,hc,he⟩ := he
    refine ⟨fun b => n*c b + if b=a then 1 else 0,fun b hb => add_nonneg (mul_nonneg hn (hc b hb)) (by positivity),?_⟩
    simp [add_smul,Finset.sum_add_distrib,mul_smul,←Finset.smul_sum,he,hm,d,ite_smul]
  have dc := (Set.ext_iff.mp eqC d).1 (combine (inCone w C eqC p hpF.1) haC)
  have dd := (Set.ext_iff.mp eqD d).1 (combine (inCone z D eqD p hpF.2) haD)
  have zero : f w i d = 0 := by
    rcases lt_trichotomy (f w i d) 0 with h|h|h
    · obtain ⟨t,ht,hch⟩ := dc
      have he : z = t := chamberInteriorUnique cs z t (wt d)
        (fun j => by by_cases e : j=i; exact e ▸ (opp ▸ neg_pos.mpr h); exact (off j e).2) hch
      rw [←he] at ht
      exact (sep ht).elim
    · exact h
    · obtain ⟨t,ht,hch⟩ := dd
      have he : w = t := chamberInteriorUnique cs w t (wt d)
        (fun j => by by_cases e : j=i; exact e ▸ h; exact (off j e).1) hch
      rw [←he] at ht
      exact (sep (.symm ht)).elim
  have df : wt d ∈ coverFacet cs w z := by
    constructor
    · intro j
      by_cases e : j=i
      · subst j; exact zero.ge
      · exact (off j e).1.le
    · intro j
      by_cases e : j=i
      · subst j; exact (opp.trans (by rw [zero,neg_zero])).ge
      · exact (off j e).2.le
  have hpair := wall df
  change form ρ (wt (n • p + a)) = 0 at hpair
  have hzero : form ρ (wt p) = 0 := wall hpF
  simpa only [map_add,map_smul,hzero,smul_zero,zero_add] using hpair

/-- If a relative-interior point is on an uncontracted chamber facet, the
entire cluster face is in every hyperplane containing that facet. -/
theorem carrierOnWall (χ : Bicolouring cs) (fan : CambrianChamberFan4) {w z : G}
    (adj : IsCover cs w z) (sep : ¬ cambrianRel4 cs χ w z) {ρ : B →₀ ℝ}
    (wall : coverFacet cs w z ⊆ hyp M ρ) {T : Finset (B →₀ ℝ)} {x : B →₀ ℝ}
    (hT : T ∈ gammaC χ) (hx : RootRelint3 T x) (hy : wtLinC17 cs χ x ∈ coverFacet cs w z) :
    ∀ a ∈ T, form ρ (wtLinC17 cs χ a) = 0 := by
  have region (v : G) := (Set.ext_iff.mp (fan B G M cs χ) (cambrianRegion4 cs χ v)).2 ⟨v,rfl⟩
  obtain ⟨C,hC,_,eqC⟩ := region w
  obtain ⟨D,hD,_,eqD⟩ := region z
  have inC : nnRootCone3 C x := (Set.ext_iff.mp eqC x).2 ⟨w,.refl _,hy.1⟩
  have inD : nnRootCone3 D x := (Set.ext_iff.mp eqD x).2 ⟨z,.refl _,hy.2⟩
  exact fun a ha => commonRaysOnWall cs χ adj sep wall eqC eqD a
    (support_subset_c17 cs χ hC hT hx inC ha) (support_subset_c17 cs χ hD hT hx inD ha)

private theorem nonnegativeCarrier (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} {x : B →₀ ℝ}
    (hC : C ∈ gammaC χ) (hx : nnRootCone3 C x) : ∃ S ∈ gammaC χ, RootRelint3 S x := by
  classical
  obtain ⟨c,hc,he⟩ := hx
  let S := C.filter (fun b => 0 < c b)
  have sub : S ⊆ C := Finset.filter_subset _ _
  obtain ⟨pos,pair⟩ := (F44.Bridge.mem_gammaC_iff _ _).1 hC
  have hS := (F44.Bridge.mem_gammaC_iff χ S).2 ⟨sub.trans pos,fun a ha b hb => pair a (sub ha) b (sub hb)⟩
  refine ⟨S,hS,c,fun b hb => (Finset.mem_filter.mp hb).2,?_⟩
  rw [←he]
  exact Finset.sum_subset sub fun b hb hn => by
    have zero := le_antisymm (le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hb,h⟩))) (hc b hb)
    simp [zero]

/-- An uncontracted cover is contained in a genuine codimension-one cluster cone
of the same mirror. This holds for reducible parabolic systems as well. -/
theorem coverInClusterWall (χ : Bicolouring cs) (fan : CambrianChamberFan4) {w z : G}
    (adj : IsCover cs w z) (sep : ¬ cambrianRel4 cs χ w z) {ρ : B →₀ ℝ}
    (wall : coverFacet cs w z ⊆ hyp M ρ) : ∃ E ∈ gammaC χ, E.card + 1 = Fintype.card B ∧
      (∀ b ∈ E, wtLinC17 cs χ b ∈ hyp M ρ) ∧
      ∀ x : B →₀ ℝ, wtLinC17 cs χ x ∈ coverFacet cs w z → nnRootCone3 E x := by
  classical
  obtain ⟨C,hC,maxC,eqC⟩ := (Set.ext_iff.mp (fan B G M cs χ) (cambrianRegion4 cs χ w)).2 ⟨w,rfl⟩
  obtain ⟨D,hD,maxD,eqD⟩ := (Set.ext_iff.mp (fan B G M cs χ) (cambrianRegion4 cs χ z)).2 ⟨z,rfl⟩
  let E := C ∩ D
  have EC : E ⊆ C := Finset.inter_subset_left
  have ED : E ⊆ D := Finset.inter_subset_right
  obtain ⟨pos,pair⟩ := (F44.Bridge.mem_gammaC_iff _ _).1 hC
  have hE := (F44.Bridge.mem_gammaC_iff χ E).2 ⟨EC.trans pos,fun a ha b hb => pair a (EC ha) b (EC hb)⟩
  have cone (x : B →₀ ℝ) (h : wtLinC17 cs χ x ∈ coverFacet cs w z) : nnRootCone3 E x := by
    have cx : nnRootCone3 C x := (Set.ext_iff.mp eqC x).2 ⟨w,.refl _,h.1⟩
    have dx : nnRootCone3 D x := (Set.ext_iff.mp eqD x).2 ⟨z,.refl _,h.2⟩
    obtain ⟨S,hS,rel⟩ := nonnegativeCarrier cs χ hC cx
    exact nnRootCone3_extend (Finset.subset_inter (support_subset_c17 cs χ hC hS rel cx)
      (support_subset_c17 cs χ hD hS rel dx)) rel
  refine ⟨E,hE,?_,fun a ha => commonRaysOnWall cs χ adj sep wall eqC eqD a (EC ha) (ED ha),cone⟩
  have smaller : E.card < C.card := by
    by_contra! h
    have eq := Finset.eq_of_subset_of_card_le EC h
    have dc := maxC D hD (eq ▸ ED)
    have share := (chamber_cone_rel_of_fan4 cs χ (cambrianRel4 cs χ)
      ⟨.refl,.symm,.trans⟩ (fan B G M cs χ) w z).1
    apply sep (share ⟨C,hC,fun x hx => (Set.ext_iff.mp eqC x).2 ⟨w,.refl _,hx⟩,
      fun x hx => dc ▸ (Set.ext_iff.mp eqD x).2 ⟨z,.refl _,hx⟩⟩)
  have cap : C.card ≤ Fintype.card B := by
    have H := span_card_le3 _ (basis3Roots cs χ C hC) (fun j : B => (simpleRoot j : B →₀ ℝ)) (by
      intro a
      rw [←expandSimple4 a.val]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
    simpa only [Fintype.card_coe] using H
  obtain ⟨i,rfl,_⟩ := adj
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  have dual (i j : B) : form (simpleRoot i) (ω j) = if i=j then 1 else 0 := hω j i
  let J := Finset.univ.erase i
  let ray (j : J) := actR w (ω j.val)
  have ev (j k : J) : form (actR w (simpleRoot k.val)) (ray j) = if k=j then 1 else 0 := by
    change form (actR w _) (actR w _) = _
    rw [F16.Glue.geometricForm_geometricRepresentation,dual]
    simp only [Subtype.val_inj]
  have li : LinearIndependent ℝ ray := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have e := congrArg (form (actR w (simpleRoot j.val))) hc
    simpa [map_sum,map_smul,ev] using e
  have span (j : J) : ray j ∈ Submodule.span ℝ (Set.range (fun a : ↥E => wtLinC17 cs χ a.val)) := by
    have fix : actR (cs.simple i) (ω j.val) = ω j.val := F8.CH.simple_apply_of_form_eq_zero cs
      ((hω j.val i).trans (if_neg (Ne.symm (Finset.mem_erase.mp j.property).1)))
    have second : actR (w*cs.simple i) (ω j.val) = ray j := by rw [F16.Glue.geometricRepresentation_mul_apply,fix]
    obtain ⟨p,hp⟩ := weightOnto cs χ (ray j)
    have inCh (v : G) (hv : actR v (ω j.val) = ray j) : ray j ∈ chamber cs v := by
      intro k
      rw [←hv,F16.Glue.geometricForm_geometricRepresentation,dual]
      split <;> norm_num
    obtain ⟨t,_,he⟩ := cone p (hp ▸ ⟨inCh w rfl,inCh _ second⟩)
    rw [←hp,←he,map_sum]
    exact Submodule.sum_mem _ fun a ha => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩)
  have lower := span_card_le3 ray li (fun a : ↥E => wtLinC17 cs χ a.val) span
  simp only [Fintype.card_coe,J,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ] at lower
  omega

end Walls

section CarrierSymmetry

private theorem image_decision {I J : Type} (d e : DecidableEq J) (f : I → J) (s : Finset I) :
    @Finset.image I J d f s = @Finset.image I J e f s := by
  ext j
  simp only [Finset.mem_image]

variable {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M G) (χ : Bicolouring cs)
local notation "actR" => F16.CoxeterSystem.geometricRepresentation cs

private theorem colourAnti_iff (d : Bool) (y : B →₀ ℝ) :
    actR (χ.prod d) y = -y ↔ ∀ i, χ.colour i ≠ d → y i = 0 := by
  classical
  constructor
  · intro he i hi
    have h := DFunLike.congr_fun he i
    rw [simpleActCoord5 cs χ d y i,if_neg hi,sub_zero,Finsupp.neg_apply] at h
    linarith
  · intro hz
    have onSimple (i : B) (hi : χ.colour i = d) : actR (χ.prod d) (simpleRoot i) = -simpleRoot i := by
      rw [F44.Bridge.prod_apply,Finset.sum_eq_single i]
      · rw [F16.Glue.geometricForm_simpleRoot_self,mul_one]; module
      · intro j hj hji
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((Finset.mem_filter.mp hj).2.trans hi.symm)]
        simp
      · simp [hi]
    conv_lhs => rw [← expandSimple4 y,map_sum]
    conv_rhs => rw [← expandSimple4 y,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : χ.colour i = d
    · rw [map_smul,onSimple i hi,smul_neg]
    · rw [hz i hi,zero_smul,map_zero,neg_zero]

private theorem negativeCoordinate (D : Finset (B →₀ ℝ)) (hD : D ∈ gammaC χ)
    {x : B →₀ ℝ} (hx : RootRelint3 D x) (i : B) :
    -simpleRoot i ∈ D ↔ x i < 0 := by
  classical
  obtain ⟨d,hd,hv⟩ := hx
  obtain ⟨hpos,hcompat⟩ := (F44.Bridge.mem_gammaC_iff _ _).1 hD
  have ev := DFunLike.congr_fun hv i
  rw [Finsupp.finsetSum_apply] at ev
  constructor
  · intro hi
    rw [Finset.sum_eq_single (-simpleRoot i)] at ev
    · have hp := hd _ hi
      simpa [←ev,simpleRoot] using hp
    · intro b hb hne
      have bz : b i = 0 := ((F49.compat_c1 cs χ).2 _ (hpos hi) _ (hpos hb) 0 i rfl).1
        (hcompat _ hi _ hb hne.symm)
      simp [bz]
    · exact fun hn => (hn hi).elim
  · intro hneg
    by_contra hi
    apply hneg.not_ge
    rw [←ev]
    apply Finset.sum_nonneg
    intro b hb
    apply mul_nonneg (hd b hb).le
    rcases (F44.Bridge.mem_aPos _ _).1 (hpos hb) with h | ⟨j,rfl⟩
    · exact h.2 i
    · have hj : j ≠ i := fun he => hi (he ▸ hb)
      simp [simpleRoot,Finsupp.single_apply,hj]

private theorem halfOnB (F : Refl) {a : B →₀ ℝ} (hap : a ∈ aPos cs)
    (avoid : ∀ i, χ.colour i = jColour F → a ≠ -simpleRoot i) :
    (Fx χ F ⟨a,0⟩).root = actR (χ.prod (!(jColour F))) a := by
  cases F with
  | S =>
    change Sphi χ a = _
    rw [F44.Bridge.sphi_eq_tau cs χ,F32.tauC,if_neg]
    · rfl
    · rintro ⟨i,hi,he⟩
      exact avoid i (by change χ.colour i = false; simpa [F44.Bridge.to32] using hi) he
  | SR => exact F44.Vert.srphi_other cs χ hap (fun ⟨i,hi,he⟩ => avoid i hi he)

/-- The carrier of a point with nonnegative J-coordinates whose lambda image lies
in span(alpha_J) is N-free and invariant under the parabolic reflection. -/
theorem invariantCarrier (F : Refl) (D : Finset (B →₀ ℝ)) (x : B →₀ ℝ) (hD : D ∈ gammaC χ)
    (hx : RootRelint3 D x) (hpos : ∀ j, χ.colour j = jColour F → 0 ≤ x j)
    (hsupp : ∀ j, χ.colour j ≠ jColour F → (actR (χ.prod false) (xv χ x)) j = 0) :
    (∀ i, χ.colour i = jColour F → -simpleRoot i ∉ D) ∧
    D.image (fun a => (Fx χ F ⟨a,0⟩).root) = D := by
  classical
  have avoid (i : B) (h : χ.colour i = jColour F) : -simpleRoot i ∉ D :=
    fun hi => ((negativeCoordinate cs χ D hD hx i).1 hi).not_ge (hpos i h)
  refine ⟨avoid,?_⟩
  let f := actR (χ.prod (!(jColour F)))
  have lin (a) (ha : a ∈ D) : (Fx χ F ⟨a,0⟩).root = f a := by
    exact halfOnB cs χ F (((F44.Bridge.mem_gammaC_iff _ _).1 hD).1 ha)
      (fun i hi he => avoid i hi (he ▸ ha))
  have anti := (colourAnti_iff cs χ (jColour F) _).2 hsupp
  have fixed : f x = x := by
    ext i
    have h := halfTranspose5 cs χ (!(jColour F)) (simpleRoot i) x
    rw [Bool.not_not,sig5_weight,sig5_weight,
      F44.Orth.form_selfAdj cs (F44.Bridge.prod_mul_self cs χ _) _ _,anti,map_neg,neg_neg] at h
    change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (wtC17 cs χ (f x)) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (wtC17 cs χ x) at h
    rw [chamber_simple_pair_c17,chamber_simple_pair_c17] at h
    cases hi : χ.colour i <;> simp [hi] at h <;> linarith
  have invol (a) : f (f a) = a := by
    change actR _ (actR _ _) = _
    rw [← F16.Glue.geometricRepresentation_mul_apply,F44.Bridge.prod_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have eqD := Finset.image_congr lin
  have rot : D.image f ∈ gammaC χ := eqD ▸ (halfFace5 cs χ F ((F44.Bridge.mem_gammaC_iff _ _).1 hD).1).2 hD
  refine (image_decision _ _ _ D).trans (eqD.trans ?_)
  obtain ⟨t,ht,he⟩ := hx
  apply basis3Unique cs χ rot hD (t ∘ f) t _ ht _ he
  · rintro _ hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa [Function.comp_def,invol] using ht a ha
  · rw [Finset.sum_image (show Function.Injective f from F16.Glue.geometricRepresentation_apply_injective cs _).injOn]
    simp only [Function.comp_apply,invol]
    calc
      _ = f (∑ a ∈ D, t a • a) := by rw [map_sum]; simp only [map_smul]
      _ = x := he ▸ fixed

end CarrierSymmetry

section ShardRestriction

variable (Q : CoxFactor) (L : Finset Q.B) {H : Type} [Group H] [Finite H]
  {N : CoxeterMatrix (↥L)} (s : CoxeterSystem N H) (χ : Bicolouring s)
  (ι : H →* Q.G) (hM : ∀ i j : ↥L, N i j = Q.M i.val j.val)
  (hs : ∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val)
  (hc : ∀ i : ↥L, χ.colour i = Q.chi.colour i.val)
  (hrange : ι.range = parabolic Q.cs (↑L))

local notation "emb" => Finsupp.lmapDomain ℝ ℝ (Subtype.val : L → Q.B)
local notation "A" => F16.CoxeterMatrix.geometricForm Q.M
local notation "P" => F16.CoxeterMatrix.geometricForm N

include hM hs in
/-- For a parabolic root each ambient shard is the entire inverse image of a parabolic shard. -/
theorem shardPreimage (π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ))
    (hπ : ∀ r y, P r (π y) = A (emb r) y) (ρ : ↥L →₀ ℝ) (hρ : ρ ∈ positiveRoots s)
    (S : Set (Q.B →₀ ℝ)) (hS : IsShard Q.cs (emb ρ) S) :
    ∃ D : Set (↥L →₀ ℝ), IsShard s ρ D ∧ S = π ⁻¹' D := by
  classical
  obtain ⟨_,p,hp,hgen,rfl⟩ := hS
  have cuts := parabolicCuts Q L s ι hM hs
  refine ⟨_,⟨hρ,π p,(hπ ρ p).trans hp,fun γ h => (hπ γ p) ▸ hgen _ ((cuts ρ γ).1 h),rfl⟩,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    exact ⟨(hπ ρ y).trans hy,fun γ h => by rw [hπ,hπ]; exact hy' _ ((cuts ρ γ).1 h)⟩
  · rintro ⟨hy,hy'⟩
    refine ⟨(hπ ρ y).symm.trans hy,?_⟩
    intro γ hγ
    let I := Finset.univ \ L
    have hz (i : Q.B) (hi : i ∈ I) : γ i = 0 :=
      cut_support Q.cs hγ (Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨j,rfl⟩
        exact (Finset.mem_sdiff.mp hi).2 j.property))
    obtain ⟨b,hb,he⟩ := F58.LinkJ0Api.descent_J0 Q.cs I s Subtype.val Subtype.val_injective
      (by simp [I]) hM γ hγ.2.1 hz
    change emb b = γ at he
    subst γ
    simpa only [hπ] using hy' b ((cuts ρ b).2 hγ)

include hM hs hrange in
/-- Inclusion of a standard parabolic preserves both weak-order lattice operations. -/
theorem inclusionWeakHom : WeakHom4 s Q.cs ι := by
  classical
  let η (v : Q.G) := Classical.choose (exists_chartHead4 Q.cs ι v)
  have hhead (v : Q.G) (i : L) : F8.IsNonneg (grp Q (v⁻¹ * ι (η v)) (simpleRoot i.val)) :=
    head_simple_nonneg4 Q.cs L s ι hs v (η v) (Classical.choose_spec (exists_chartHead4 Q.cs ι v)) i
  have head := headInv4 Q L s ι hM hs η hhead
  have inc := embedInv4 Q L s ι hM hs
  have liftRoot := fun (x : H) {a} (ha : a ∈ positiveRoots Q.cs) (hn : negRoot4 Q.cs (ι x) a) =>
    inverted_root_lifts4 Q L s ι hM hs hrange x ha hn
  have incl {x y : H} (h : weakLe4 s x y) : weakLe4 Q.cs (ι x) (ι y) := by
    intro a ha hneg
    obtain ⟨b,hb,rfl⟩ := liftRoot x ha hneg
    exact (inc y b).2 (h _ hb ((inc x b).1 hneg))
  have left (v : Q.G) (x : H) (h : weakLe4 Q.cs v (ι x)) : weakLe4 s (η v) x :=
    fun a ha hn => (inc x a).1 (h _ (positive_embed4 Q L s ι hM hs ha) ((head v a ha).2 hn))
  have right (x : H) (v : Q.G) : weakLe4 Q.cs (ι x) v ↔ weakLe4 s x (η v) := by
    constructor
    · intro h a ha hn
      exact (head v a ha).1 (h _ (positive_embed4 Q L s ι hM hs ha) ((inc x a).2 hn))
    · intro h a ha hn
      obtain ⟨b,hb,rfl⟩ := liftRoot x ha hn
      exact (head v b hb).2 (h b hb ((inc x b).1 hn))
  constructor
  · intro x y z h
    refine ⟨incl h.1,incl h.2.1,?_⟩
    intro v hvx hvy a ha hn
    obtain ⟨b,hb,rfl⟩ := liftRoot x ha (hvx _ ha hn)
    exact (inc z b).2 (h.2.2 _ (left v x hvx) (left v y hvy) _ hb ((head v b hb).1 hn))
  · intro x y z h
    exact ⟨incl h.1,incl h.2.1,fun v hx hy =>
      (right z v).2 (h.2.2 _ ((right x v).1 hx) ((right y v).1 hy))⟩

include hM hs hc hrange in
/-- A Cambrian contraction in the parabolic stays contracted after inclusion. -/
theorem inclusionCambrian {x y : H} (h : cambrianRel4 s χ x y) :
    cambrianRel4 Q.cs Q.chi (ι x) (ι y) := by
  apply cambrianRel4_map s χ Q.cs Q.chi ι (inclusionWeakHom Q L s ι hM hs hrange) _ h
  intro x y hxy
  obtain ⟨j,k,hj,hk,hm,bx,by'⟩ := hxy
  have inv := embedInv4 Q L s ι hM hs
  have simpInv (x : H) (i : ↥L) :
      negRoot4 Q.cs (ι x) (simpleRoot i.val) ↔ negRoot4 s x (simpleRoot i) := by
    simpa only [embedR4,Finsupp.lmapDomain_apply,F49.ProdApiAuxBlock.mapDomain_simpleRoot] using inv x (simpleRoot i)
  have branch (z : H) (hz : blackBranch4 s j k z) : blackBranch4 Q.cs j.val k.val (ι z) := by
    refine ⟨?_,(simpInv z k).2 hz.2.1,fun hn => hz.2.2 ((simpInv z j).1 hn)⟩
    intro a ha hn i hij hik
    obtain ⟨b,hb,rfl⟩ := inverted_root_lifts4 Q L s ι hM hs hrange z ha hn
    change Finsupp.mapDomain Subtype.val b i = 0
    by_cases hi : i ∈ L
    · let l : ↥L := ⟨i,hi⟩
      change Finsupp.mapDomain Subtype.val b (Subtype.val l) = 0
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact hz.1 b hb ((inv z b).1 hn) l (fun e => hij (congrArg Subtype.val e))
        (fun e => hik (congrArg Subtype.val e))
    · exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l,he⟩ => hi (he ▸ l.property))
  exact .gen ⟨j.val,k.val,(hc j).symm.trans hj,(hc k).symm.trans hk,(hM j k) ▸ hm,branch x bx,branch y by'⟩

include hM hs hc hrange in
/-- Lemma F in shard form. Projection takes the unique kept shard onto the kept shard
of the parabolic, and the ambient shard is exactly its inverse image. -/
theorem keptShardPreimage (one : SHARDONE)
    (π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ)) (hπ : ∀ r y, P r (π y) = A (emb r) y)
    (ρ : ↥L →₀ ℝ) (hρ : ρ ∈ positiveRoots s) (S : Set (Q.B →₀ ℝ))
    (hS : IsShard Q.cs (emb ρ) S) (hkeep : ¬ Removed Q.cs (cambrianRel4 Q.cs Q.chi) (emb ρ) S) :
    ∃! D : Set (↥L →₀ ℝ), (IsShard s ρ D ∧ ¬ Removed s (cambrianRel4 s χ) ρ D) ∧
      S = π ⁻¹' D := by
  obtain ⟨D,hD,pre⟩ := shardPreimage Q L s ι hM hs π hπ ρ hρ S hS
  have chamberMap (x : H) : Set.MapsTo π (chamber Q.cs (ι x)) (chamber s x) := by
    intro y hy i
    rw [hπ]
    change 0 ≤ A (Finsupp.mapDomain Subtype.val
      (F16.CoxeterSystem.geometricRepresentation s x (simpleRoot i))) y
    rw [← F49.BaseApi.transport_apply Q.cs s Subtype.val hM ι hs,
      F49.ProdApiAuxBlock.mapDomain_simpleRoot]
    exact hy i.val
  have keep : ¬ Removed s (cambrianRel4 s χ) ρ D := by
    rintro ⟨x,y,⟨⟨i,he,_⟩,_,hf⟩,hxy⟩
    apply hkeep
    have adj : ι y = ι x * Q.cs.simple i.val := by rw [he,map_mul,hs]
    have facet : coverFacet Q.cs (ι x) (ι y) ⊆ S := by
      rw [pre]
      intro v hv
      exact hf ⟨chamberMap x hv.1,chamberMap y hv.2⟩
    have con := inclusionCambrian Q L s χ ι hM hs hc hrange hxy
    have hn : Q.cs.length (ι y) ≠ Q.cs.length (ι x) := by
      rw [adj]
      exact Q.cs.length_mul_simple_ne _ _
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · refine ⟨ι y,ι x,⟨⟨i.val,?_,hlt⟩,hS,fun _ hv => facet ⟨hv.2,hv.1⟩⟩,.symm con⟩
      rw [adj,mul_assoc,Q.cs.simple_mul_simple_self,mul_one]
    · exact ⟨ι x,ι y,⟨⟨i.val,adj,hlt⟩,hS,facet⟩,con⟩
  exact ⟨D,⟨⟨hD,keep⟩,pre⟩,fun D' hD' =>
    (one (↥L) H N s χ ρ hρ).unique hD'.1 ⟨hD,keep⟩⟩

include hM hs hc hrange in
/-- The wall projection lemma on chamber facets: every point of an uncontracted cover
over a parabolic mirror projects to an uncontracted parabolic cover in the same mirror. -/
theorem wallProjects (contr : SHARDCONTR) (one : SHARDONE)
    (π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ)) (hπ : ∀ r y, P r (π y) = A (emb r) y)
    (ρ : ↥L →₀ ℝ) (hρ : ρ ∈ positiveRoots s) (w : Q.G) (i : Q.B)
    (hlen : Q.cs.length w < Q.cs.length (w * Q.cs.simple i))
    (hw : grp Q w (simpleRoot i) = emb ρ) (hwall : ¬ cambrianRel4 Q.cs Q.chi w (w * Q.cs.simple i)) :
    ∀ y ∈ coverFacet Q.cs w (w * Q.cs.simple i), ∃ x z : H,
      IsCover s x z ∧ ¬ cambrianRel4 s χ x z ∧ coverFacet s x z ⊆ hyp N ρ ∧ π y ∈ coverFacet s x z := by
  obtain ⟨S,hS⟩ := facetHasShard Q.cs w i hlen
  change CoverInShard Q.cs w (w * Q.cs.simple i) (grp Q w (simpleRoot i)) S at hS
  rw [hw] at hS
  have keep : ¬ Removed Q.cs (cambrianRel4 Q.cs Q.chi) (emb ρ) S := by
    rintro ⟨a,b,hc',hab⟩
    exact hwall ((contr Q.B Q.G Q.M Q.cs _ (LSCAMBK.unitProof_CAMBK.1 _ _ _ _ _) _ _ _ _ _ _ hc' hS).1 hab)
  obtain ⟨D,⟨⟨hD,keepD⟩,pre⟩,_⟩ := keptShardPreimage Q L s χ ι hM hs hc hrange one π hπ ρ hρ S hS.2.1 keep
  intro y hy
  have hym : π y ∈ D := show y ∈ π ⁻¹' D from pre ▸ hS.2.2 hy
  obtain ⟨x,z,hc',hv⟩ := shardCoveredByFacets s hD _ hym
  refine ⟨x,z,hc'.1,fun con => keepD ⟨x,z,hc',con⟩,?_,hv⟩
  obtain ⟨_,p,_,_,he⟩ := hD
  intro v h
  exact (show v ∈ {u | u ∈ hyp N ρ ∧ ∀ γ, Cuts s ρ γ → 0 ≤ P γ p * P γ u} from he ▸ hc'.2.2 h).1

include hc in
/-- In lambda coordinates the orthogonal projection is coordinate restriction. -/
theorem projectWeight (π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ)) (hπ : ∀ r y, P r (π y) = A (emb r) y)
    (a : Q.B →₀ ℝ) : π (lam Q a) =
      F16.CoxeterSystem.geometricRepresentation s (χ.prod false) (xv χ (a.subtypeDomain (· ∈ L))) := by
  apply sub_eq_zero.mp
  apply F58.BaseApi.form_eq_zero s
  intro i
  rw [map_sub,sub_eq_zero,hπ]
  exact (chamber_coord_pair4 Q.cs Q.chi L s χ hc (simpleRoot i) a).symm

include hM hs hc hrange in
/-- RL in the inherited parabolic chart, for an arbitrary node set: the entire closed
cone of an ambient face projects into one maximal parabolic cone in root coordinates. -/
theorem parabolicConeRestriction (fan : CambrianChamberFan4) (T : Finset (Q.B →₀ ℝ))
    (hT : T ∈ gammaC Q.chi) :
    ∃ D ∈ gammaC χ, (∀ E ∈ gammaC χ, D ⊆ E → E = D) ∧ ∀ a : Q.B →₀ ℝ,
      (∃ c : (Q.B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 ≤ c b) ∧ ∑ b ∈ T, c b • b = a) →
      ∃ d : (↥L →₀ ℝ) → ℝ, (∀ b ∈ D, 0 ≤ d b) ∧ ∑ b ∈ D, d b • b = a.subtypeDomain (· ∈ L) := by
  classical
  obtain ⟨C,hC,hTC,hm⟩ := extends_max4 (gammaC Q.chi) hT
  have ha : {a | nnRootCone3 C a} ∈ Set.range (cambrianRegion4 Q.cs Q.chi) := by
    rw [← fan Q.B Q.G Q.M Q.cs Q.chi]
    exact ⟨C,hC,hm,rfl⟩
  obtain ⟨w,hw⟩ := ha
  let η (v : Q.G) := Classical.choose (exists_chartHead4 Q.cs ι v)
  have hη (v) : chartHead4 Q.cs ι v (η v) := Classical.choose_spec (exists_chartHead4 Q.cs ι v)
  have hhead (v : Q.G) (i : L) : F8.IsNonneg (grp Q (v⁻¹ * ι (η v)) (simpleRoot i.val)) :=
    head_simple_nonneg4 Q.cs L s ι hs v (η v) (hη v) i
  have hweak := weakHeadHom4 Q L s ι hM hs hrange η hhead
  have hgen (v z : Q.G) (h : cambrianGenerator4 Q.cs Q.chi v z) : cambrianRel4 s χ (η v) (η z) :=
    cambrianGenerator4_head Q.cs Q.chi s χ η hM hc (fun b hb => positive_embed4 Q L s ι hM hs hb)
      (fun v b hb => (headInv4 Q L s ι hM hs η hhead v b hb).symm) h
  have hb : cambrianRegion4 s χ (η w) ∈ {K : Set (↥L →₀ ℝ) | ∃ D ∈ gammaC χ,
      (∀ E ∈ gammaC χ, D ⊆ E → E = D) ∧ {v | nnRootCone3 D v} = K} := by
    rw [fan (↥L) H N s χ]
    exact ⟨η w,rfl⟩
  obtain ⟨D,hD,maxD,hreg⟩ := hb
  refine ⟨D,hD,maxD,?_⟩
  intro a h
  obtain ⟨c,hc',he⟩ := h
  have haC : nnRootCone3 C a := by
    rw [← he]
    exact nnRootCone3_sum C T id c hc' (fun b hb => nnRootCone3_mem (hTC hb))
  have hr : a ∈ cambrianRegion4 Q.cs Q.chi w := by rw [hw]; exact haC
  obtain ⟨z,hz,hza⟩ := hr
  change a.subtypeDomain (· ∈ L) ∈ {v | nnRootCone3 D v}
  rw [hreg]
  exact ⟨η z,cambrianRel4_map Q.cs Q.chi s χ η hweak hgen hz,
    chamber_projection_chart4 Q.cs Q.chi L s χ ι hM hc hs z (η z) (hη z) a hza⟩

include hM hs hc hrange in
/-- The common carrier contains every projected ray. All strictly positive combinations
of the projections have that very face as their unique carrier, including at the origin. -/
theorem projectedCarrier (fan : CambrianChamberFan4) (T : Finset (Q.B →₀ ℝ))
    (hT : T ∈ gammaC Q.chi) :
    ∃ D ∈ gammaC χ,
      (∀ a ∈ T, ∃ c : (↥L →₀ ℝ) → ℝ, (∀ b ∈ D, 0 ≤ c b) ∧
        ∑ b ∈ D, c b • b = a.subtypeDomain (· ∈ L)) ∧
      ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → ∀ E ∈ gammaC χ,
        RootRelint3 E (∑ a ∈ T, t a • a.subtypeDomain (· ∈ L)) ↔ E = D := by
  classical
  obtain ⟨C,hC,_,inC⟩ := parabolicConeRestriction Q L s χ ι hM hs hc hrange fan T hT
  have rootsIn (a : Q.B →₀ ℝ) (ha : a ∈ T) := inC a (nnRootCone3_mem ha)
  choose! c hnon he using rootsIn
  let D := C.filter fun b => ∃ a ∈ T, 0 < c a b
  have sub : D ⊆ C := Finset.filter_subset _ _
  have hD : D ∈ gammaC χ := by
    obtain ⟨hp,hpair⟩ := (F44.Bridge.mem_gammaC_iff _ _).1 hC
    exact (F44.Bridge.mem_gammaC_iff _ _).2 ⟨sub.trans hp,fun a ha b hb => hpair _ (sub ha) _ (sub hb)⟩
  have restr (a) (ha : a ∈ T) : ∑ b ∈ D, c a b • b = a.subtypeDomain (· ∈ L) := by
    rw [← he a ha]
    apply Finset.sum_subset sub
    intro b hb hout
    have hz : c a b = 0 := le_antisymm (le_of_not_gt (fun h => hout (Finset.mem_filter.mpr ⟨hb,a,ha,h⟩))) (hnon a ha b hb)
    rw [hz,zero_smul]
  refine ⟨D,hD,fun a ha => ⟨c a,fun b hb => hnon a ha b (sub hb),restr a ha⟩,?_⟩
  intro t ht E hE
  let d (b : ↥L →₀ ℝ) := ∑ a ∈ T, t a * c a b
  have hd (b) (hb : b ∈ D) : 0 < d b := by
    obtain ⟨a,ha,hpos⟩ := (Finset.mem_filter.mp hb).2
    exact (mul_pos (ht a ha) hpos).trans_le (Finset.single_le_sum
      (fun z hz => mul_nonneg (ht z hz).le (hnon z hz b (sub hb))) ha)
  have sum : ∑ b ∈ D, d b • b = ∑ a ∈ T, t a • a.subtypeDomain (· ∈ L) := by
    simp only [d,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a ha => by rw [← Finset.smul_sum,restr a ha]
  exact ⟨fun ⟨w,hw,hsum⟩ => basis3Unique s χ hE hD w d hw hd hsum sum,
    fun eq => eq ▸ ⟨d,hd,sum⟩⟩

include hM hs hc hrange in
/-- For every nonempty invariant
B-face the sum of its ambient weights already lies in the parabolic, and its
nonzero projected carrier is N-free and invariant. -/
theorem firstBlockCarrier (fan : CambrianChamberFan4) (F : Refl)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (hne : T.Nonempty) (hB : ∀ i, InJ Q F i → -simpleRoot i ∉ T)
    (hclosed : T.image (partner3 Q F) = T) :
    let x := ∑ a ∈ T, a.subtypeDomain (· ∈ L)
    let y := F16.CoxeterSystem.geometricRepresentation s (χ.prod false) (xv χ x)
    emb y = ∑ a ∈ T, lam Q a ∧ y ≠ 0 ∧ (∀ i, χ.colour i ≠ jColour F → y i = 0) ∧
    ∃ D ∈ gammaC χ, (∀ i, χ.colour i = jColour F → -simpleRoot i ∉ D) ∧
      D.image (fun a => (Fx χ F ⟨a,0⟩).root) = D ∧
      (∀ a ∈ T, ∃ c : (↥L →₀ ℝ) → ℝ, (∀ b ∈ D, 0 ≤ c b) ∧ ∑ b ∈ D, c b • b = a.subtypeDomain (· ∈ L)) ∧
      ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → RootRelint3 D (∑ a ∈ T, t a • a.subtypeDomain (· ∈ L)) := by
  classical
  intro x y
  let Y := ∑ a ∈ T, lam Q a
  have anti : grp Q (Q.chi.prod (jColour F)) Y = -Y := by
    have he : ∑ a ∈ T, lam Q (partner3 Q F a) = Y := by
      conv_rhs => unfold Y; rw [← hclosed,Finset.sum_image (partner3_involutive Q F).injective.injOn]
    simp only [lam_partner_linear4,Finset.sum_neg_distrib,← map_sum] at he
    exact neg_eq_iff_eq_neg.mp he
  have supp := (colourAnti_iff Q.cs Q.chi (jColour F) Y).1 anti
  let z := Y.subtypeDomain (· ∈ L)
  have lift : emb z = Y := by
    ext i
    by_cases hi : i ∈ L
    · let j : ↥L := ⟨i,hi⟩
      change Finsupp.mapDomain Subtype.val z (Subtype.val j) = Y j.val
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; rfl
    · change Finsupp.mapDomain Subtype.val z i = Y i
      rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j,e⟩ => hi (e ▸ j.property))]
      exact (supp i (fun h => hi (hJL i h))).symm
  obtain ⟨π,hπ,_⟩ := parabolicProjection Q L s χ
  have projEmb (b : ↥L →₀ ℝ) : π (emb b) = b := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero s
    intro i
    rw [map_sub,sub_eq_zero,hπ]
    change A (Finsupp.mapDomain Subtype.val (simpleRoot i)) (Finsupp.mapDomain Subtype.val b) = _
    rw [F49.ProdApiAuxBlock.mapDomain_simpleRoot,F49.BaseApi.form_mapDomain _ hM]
  have eqy : π Y = y := by
    change π (∑ a ∈ T, lam Q a) = wtLinC17 s χ (∑ a ∈ T, a.subtypeDomain (· ∈ L))
    simp only [map_sum]
    exact Finset.sum_congr rfl fun a _ => projectWeight Q L s χ hc π hπ a
  have yz : y = z := eqy.symm.trans (lift ▸ projEmb z)
  have ysup (i : ↥L) (hi : χ.colour i ≠ jColour F) : y i = 0 := by
    rw [yz]; exact supp i.val (fun h => hi ((hc i).trans h))
  have nz : y ≠ 0 := by
    intro h
    have hY : Y = 0 := by rw [←lift,←yz,h,map_zero]
    let v := ∑ a ∈ T, a
    have hv : lamLin4 Q v = 0 := by
      change lamLin4 Q (∑ a ∈ T, a) = 0
      rw [map_sum]
      exact hY
    have v0 : v = 0 := by
      ext i
      have hp := congrArg (A (simpleRoot i)) hv
      change A (simpleRoot i) (lam Q v) = A (simpleRoot i) 0 at hp
      rw [projection3_pairing,map_zero] at hp
      cases hcol : Q.chi.colour i <;> simp [hcol] at hp <;> exact hp
    have empty : (∅ : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi :=
      (F44.Bridge.mem_gammaC_iff _ _).2 ⟨by simp,by simp⟩
    exact hne.ne_empty (basis3Unique Q.cs Q.chi hT empty (fun _ => 1) (fun _ => 0)
      (by simp) (by simp) (by simpa only [one_smul] using v0) (by simp))
  obtain ⟨D,hD,hinside,hcar⟩ := projectedCarrier Q L s χ ι hM hs hc hrange fan T hT
  have rel : RootRelint3 D x := by
    simpa only [x,one_smul] using (hcar (fun _ => 1) (by simp) D hD).2 rfl
  have pos (i : ↥L) (hi : χ.colour i = jColour F) : 0 ≤ x i := by
    change 0 ≤ (∑ a ∈ T, a.subtypeDomain (· ∈ L)) i
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_nonneg
    intro a ha
    rcases (F44.Bridge.mem_aPos _ _).1 (((F44.Bridge.mem_gammaC_iff _ _).1 hT).1 ha) with hp|⟨j,rfl⟩
    · exact hp.2 i.val
    · have hj : j ≠ i.val := fun he => hB i.val ((hc i).symm.trans hi) (he ▸ ha)
      simp [Finsupp.subtypeDomain_apply,simpleRoot,Finsupp.single_apply,hj]
  have inv := invariantCarrier s χ F D x hD rel pos ysup
  exact ⟨yz ▸ lift,nz,ysup,D,hD,inv.1,(image_decision _ _ _ D).trans inv.2,hinside,
    fun t ht => (hcar t ht D hD).2 rfl⟩

include hM hs hc hrange in
/-- The ST wall implication for a projected carrier: a witnessing ambient wall
through the positive sum forces every parabolic carrier ray to lie in that mirror. -/
theorem projectedWallCarrier (fan : CambrianChamberFan4) (contr : SHARDCONTR) (one : SHARDONE)
    (T : Finset (Q.B →₀ ℝ)) (t : (Q.B →₀ ℝ) → ℝ) (D : Finset (↥L →₀ ℝ))
    (hD : D ∈ gammaC χ) (hx : RootRelint3 D (∑ a ∈ T, t a • a.subtypeDomain (· ∈ L)))
    (ρ : ↥L →₀ ℝ) (hρ : ρ ∈ positiveRoots s) (w : Q.G) (i : Q.B)
    (hlen : Q.cs.length w < Q.cs.length (w * Q.cs.simple i)) (hw : grp Q w (simpleRoot i) = emb ρ)
    (uncon : ¬ cambrianRel4 Q.cs Q.chi w (w * Q.cs.simple i))
    (hy : (∑ a ∈ T, t a • lam Q a) ∈ coverFacet Q.cs w (w * Q.cs.simple i)) :
    ∀ b ∈ D, P ρ (wtLinC17 s χ b) = 0 := by
  obtain ⟨π,hπ,_⟩ := parabolicProjection Q L s χ
  obtain ⟨x,z,hc',hsep,hwall,hp⟩ := wallProjects Q L s χ ι hM hs hc hrange contr one π hπ
    ρ hρ w i hlen hw uncon _ hy
  apply carrierOnWall s χ fan hc' hsep hwall hD hx
  have step (a : Q.B →₀ ℝ) : π (lam Q a) = wtLinC17 s χ (a.subtypeDomain (· ∈ L)) :=
    projectWeight Q L s χ hc π hπ a
  simpa only [map_sum,map_smul,step] using hp

include hM hs hrange in
/-- A parabolic element fixes an ambient vector exactly when it fixes its orthogonal projection. -/
theorem fixesProjection (π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥L →₀ ℝ)) (hπ : ∀ r y, P r (π y) = A (emb r) y)
    (g : H) (y : Q.B →₀ ℝ) :
    grp Q (ι g) y = y ↔ F16.CoxeterSystem.geometricRepresentation s g (π y) = π y := by
  let e := emb
  let z := y - e (π y)
  have hz (j : Q.B) (hj : j ∈ L) : grp Q (Q.cs.simple j) z = z := by
    let i : ↥L := ⟨j,hj⟩
    apply F8.CH.simple_apply_of_form_eq_zero Q.cs
    change A (simpleRoot i.val) (y - e (π y)) = 0
    rw [map_sub,sub_eq_zero]
    have he := hπ (simpleRoot i) y
    change P (simpleRoot i) (π y) = A (Finsupp.mapDomain Subtype.val (simpleRoot i)) y at he
    rw [F49.ProdApiAuxBlock.mapDomain_simpleRoot] at he
    exact he.symm.trans (F49.BaseApi.form_mapDomain Subtype.val hM i (π y)).symm
  have fixed := parabolic_fixes Q L hz (g := ι g) (hrange ▸ (show ι g ∈ ι.range from ⟨g,rfl⟩))
  have hv : grp Q (ι g) (e (π y)) = e (F16.CoxeterSystem.geometricRepresentation s g (π y)) :=
    F49.BaseApi.transport_apply Q.cs s Subtype.val hM ι hs g (π y)
  change grp Q (ι g) (y - e (π y)) = y - e (π y) at fixed
  rw [map_sub,hv] at fixed
  constructor
  · intro h
    apply Finsupp.mapDomain_injective Subtype.val_injective
    rw [h] at fixed
    exact sub_right_inj.mp fixed
  · intro h
    rw [h] at fixed
    exact sub_left_inj.mp fixed

include hM hs hc hrange in
/-- The unconditional stabilizer inclusion in ST and PCL-2, together with the
positive-sum characterization that prevents substitution of a different carrier. -/
theorem carrierStabilizerLe (fan : CambrianChamberFan4) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ D ∈ gammaC χ, (∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) →
      RootRelint3 D (∑ a ∈ T, t a • a.subtypeDomain (· ∈ L))) ∧ ∀ g : H,
      (∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation s g (wtLinC17 s χ b) = wtLinC17 s χ b) →
      ∀ a ∈ T, grp Q (ι g) (lam Q a) = lam Q a := by
  obtain ⟨D,hD,inside,carrier⟩ := projectedCarrier Q L s χ ι hM hs hc hrange fan T hT
  obtain ⟨π,hπ,_⟩ := parabolicProjection Q L s χ
  refine ⟨D,hD,fun t ht => (carrier t ht D hD).2 rfl,?_⟩
  intro g fixed a ha
  apply (fixesProjection Q L s ι hM hs hrange π hπ g _).2
  obtain ⟨c,_,he⟩ := inside a ha
  have step : π (lam Q a) = wtLinC17 s χ (a.subtypeDomain (· ∈ L)) := projectWeight Q L s χ hc π hπ a
  rw [step,←he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun b hb => by simp only [map_smul,fixed b hb]

include hM hs hc hrange in
/-- PCL-3 at the level of first-block faces. A parabolic B-carrier with fixed sheet
condition lifts to an invariant ambient B-carrier giving an actual face in the first block. -/
theorem liftParabolicCarrier (fan : CambrianChamberFan4) (F : Refl) (u p : Q.G)
    (hp : p ∈ parabolic Q.cs (↑L)) (hJL : ∀ i, InJ Q F i → i ∈ L)
    (g : H) (hg : ι g = Q.chi.prod (jColour F) * (p⁻¹*u*p))
    (D : Finset (↥L →₀ ℝ)) (x : ↥L →₀ ℝ) (hD : D ∈ gammaC χ) (hx : RootRelint3 D x)
    (hB : ∀ j, χ.colour j = jColour F → -simpleRoot j ∉ D)
    (hsupp : ∀ j, χ.colour j ≠ jColour F → wtLinC17 s χ x j = 0)
    (hfix : ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation s g (wtLinC17 s χ b) = wtLinC17 s χ b) :
    ∃ d : Q.B →₀ ℝ, lam Q d = emb (wtLinC17 s χ x) ∧ d.subtypeDomain (· ∈ L) = x ∧
      ∃ T ∈ gammaC Q.chi, RootRelint3 T d ∧ (∀ i, InJ Q F i → -simpleRoot i ∉ T) ∧
      (∀ a ∈ T, partner3 Q F a ∈ T) ∧ sheetOrbitFace3 Q F p T ∈ Ublk Q F u 1 L (cw Q)⁻¹ := by
  classical
  let y := emb (wtLinC17 s χ x)
  let d : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i =>
    if Q.chi.colour i then 2 * A (simpleRoot i) y else -(2 * A (simpleRoot i) y)
  have eqd : lam Q d = y := by
    apply lam_ext4 Q
    intro i
    rw [projection3_pairing]
    cases hh : Q.chi.colour i <;> simp [d,hh] <;> ring
  have rest : d.subtypeDomain (· ∈ L) = x := by
    ext i
    have he : A (simpleRoot i.val) (lam Q d) = P (simpleRoot i) (wtLinC17 s χ x) :=
      eqd ▸ F49.BaseApi.form_mapDomain Subtype.val hM i _
    change A (simpleRoot i.val) (lam Q d) = P (simpleRoot i) (wtC17 s χ x) at he
    rw [projection3_pairing,chamber_simple_pair_c17,hc] at he
    cases h : Q.chi.colour i.val <;> simp [h] at he <;> exact he
  obtain ⟨T,hT,ht⟩ := gammaC_positive_expansion3 Q d
  have dpos (i : Q.B) (hi : Q.chi.colour i = jColour F) : 0 ≤ d i := by
    let j : ↥L := ⟨i,hJL i hi⟩
    have hn := mt (negativeCoordinate s χ D hD hx j).2 (hB j ((hc j).trans hi))
    exact (DFunLike.congr_fun rest j) ▸ le_of_not_gt hn
  have dsupp (i : Q.B) (hi : Q.chi.colour i ≠ jColour F) : lam Q d i = 0 := by
    rw [eqd]
    by_cases h : i ∈ L
    · let j : ↥L := ⟨i,h⟩
      change Finsupp.mapDomain Subtype.val (wtLinC17 s χ x) (Subtype.val j) = 0
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact hsupp j (fun hh => hi ((hc j).symm.trans hh))
    · exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j,he⟩ => h (he ▸ j.property))
  obtain ⟨avoid,inv⟩ := invariantCarrier Q.cs Q.chi F T d hT ht dpos dsupp
  have closed (a) (ha : a ∈ T) : partner3 Q F a ∈ T := by
    have lin := halfOnB Q.cs Q.chi F (((F44.Bridge.mem_gammaC_iff _ _).1 hT).1 ha)
      (fun i hi he => avoid i hi (he ▸ ha))
    have mem : (Fx Q.chi F ⟨a,0⟩).root ∈ T :=
      (show T.image (fun z => (Fx Q.chi F ⟨z,0⟩).root) = T from (image_decision _ _ _ T).trans inv) ▸
        Finset.mem_image_of_mem (fun z => (Fx Q.chi F ⟨z,0⟩).root) ha
    exact (show (Fx Q.chi F ⟨a,0⟩).root = partner3 Q F a from lin) ▸ mem
  refine ⟨d,eqd,rest,T,hT,ht,avoid,closed,?_⟩
  apply sheet_face_of_carrier3 Q F u L p hp T hT (fun a ha ⟨i,hi,he⟩ => avoid i hi (he ▸ ha)) closed
  obtain ⟨E,hE,inside,car⟩ := projectedCarrier Q L s χ ι hM hs hc hrange fan T hT
  obtain ⟨t,htpos,sum⟩ := ht
  have sum' : ∑ a ∈ T, t a • a.subtypeDomain (· ∈ L) = x := by
    ext j
    have hh := DFunLike.congr_fun sum j.val
    rw [Finsupp.finsetSum_apply] at hh ⊢
    exact hh.trans (DFunLike.congr_fun rest j)
  have ED := (car t htpos D hD).1 (sum' ▸ hx)
  subst E
  obtain ⟨π,hπ,_⟩ := parabolicProjection Q L s χ
  intro a ha
  obtain ⟨c,_,he⟩ := inside a ha
  have fp : F16.CoxeterSystem.geometricRepresentation s g (π (lam Q a)) = π (lam Q a) := by
    have pw : π (lam Q a) = wtLinC17 s χ (a.subtypeDomain (· ∈ L)) := projectWeight Q L s χ hc π hπ a
    rw [pw,←he,map_sum,map_sum]
    exact Finset.sum_congr rfl fun b hb => by simp only [map_smul,hfix b hb]
  have fixed := (fixesProjection Q L s ι hM hs hrange π hπ g (lam Q a)).2 fp
  rw [hg] at fixed
  have hh := congrArg (grp Q (Q.chi.prod (jColour F))) fixed
  change vec Q _ (vec Q _ _) = _ at hh
  rw [←vec_mul,←mul_assoc,F44.Bridge.prod_mul_self,one_mul] at hh
  exact hh

end ShardRestriction

section FanWalls

private theorem ascendingMirror (Q : CoxFactor) {r y : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs)
    (hy : y ∈ hyp Q.M r) : ∃ w : Q.G, ∃ i : Q.B, Q.cs.length w < Q.cs.length (w * Q.cs.simple i) ∧
      grp Q w (simpleRoot i) = r ∧ y ∈ coverFacet Q.cs w (w * Q.cs.simple i) := by
  obtain ⟨w,i,hw,sign⟩ := mirrorCoveredByFacets Q.cs hr hy
  have orient (z : Q.G) (len : Q.cs.length z < Q.cs.length (z * Q.cs.simple i))
      (s : grp Q z (simpleRoot i) = r ∨ grp Q z (simpleRoot i) = -r) : grp Q z (simpleRoot i) = r := by
    rcases s with s|s
    · exact s
    · exfalso
      apply F16.Glue.root_ne_zero Q.cs hr.1
      ext k
      have hh : 0 ≤ (grp Q z (simpleRoot i)) k := F8.nonneg_of_length_lt Q.cs z i len k
      rw [s,Finsupp.neg_apply] at hh
      exact le_antisymm (neg_nonneg.mp hh) (hr.2 k)
  rcases (Q.cs.length_mul_simple_ne w i).lt_or_gt with len|len
  · let z := w * Q.cs.simple i
    have eq : z * Q.cs.simple i = w := Q.cs.simple_mul_simple_cancel_right i
    have len' : Q.cs.length z < Q.cs.length (z * Q.cs.simple i) := eq.symm ▸ len
    refine ⟨z,i,len',orient z len' ?_,?_⟩
    · change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple i) (simpleRoot i) = _ ∨
        F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple i) (simpleRoot i) = _
      rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot]
      rcases sign with h|h
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl ((congrArg Neg.neg h).trans (neg_neg r))
    · rw [eq]
      exact ⟨hw.2,hw.1⟩
  · exact ⟨w,i,len,orient w len sign,hw⟩

/-- Every point of a cluster facet in a reflecting hyperplane is on an
uncontracted chamber facet in that same hyperplane, including boundary points. -/
theorem clusterWallCovered (Q : CoxFactor) (fan : CambrianChamberFan4) (T : Finset (Q.B →₀ ℝ))
    (hT : T ∈ gammaC Q.chi) (rank : T.card + 1 = Fintype.card Q.B)
    (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) (hwall : ∀ a ∈ T, lam Q a ∈ hyp Q.M r)
    (x : Q.B →₀ ℝ) (hx : ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 ≤ t a) ∧ ∑ a ∈ T, t a • a = x) :
    ∃ w : Q.G, ∃ i : Q.B, Q.cs.length w < Q.cs.length (w * Q.cs.simple i) ∧
      grp Q w (simpleRoot i) = r ∧ ¬ cambrianRel4 Q.cs Q.chi w (w * Q.cs.simple i) ∧
      lam Q x ∈ coverFacet Q.cs w (w * Q.cs.simple i) := by
  classical
  letI := Fintype.ofFinite Q.G
  let b := ∑ a ∈ T, a
  let f (k : Q.G × Q.B) := chamberPair5 Q k.1 k.2
  obtain ⟨n,hn,shift⟩ := shiftC17 (fun k => f k x) (fun k => f k b)
  let d := n • x + b
  obtain ⟨t,ht,sum⟩ := hx
  have rel : RootRelint3 T d := by
    refine ⟨fun a => n*t a+1,fun a ha => by linarith [mul_nonneg hn.le (ht a ha)],?_⟩
    simp only [add_smul,one_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,sum,b,d]
  have hd : lam Q d ∈ hyp Q.M r := by
    obtain ⟨c,_,eq⟩ := rel
    change form4 Q r (lamLin4 Q d) = 0
    rw [←eq,map_sum,map_sum]
    exact Finset.sum_eq_zero fun a ha => by
      simp only [map_smul,show form4 Q r (lamLin4 Q a) = 0 from hwall a ha,smul_zero]
  obtain ⟨w,i,hlen,he,hf⟩ := ascendingMirror Q hr hd
  have carry (v : Q.G) (hy : lam Q d ∈ chamber Q.cs v) : lam Q x ∈ chamber Q.cs v := by
    intro j
    apply shift (v,j)
    simpa only [d,map_add,map_smul,smul_eq_mul] using (show 0 ≤ f (v,j) d from hy j)
  refine ⟨w,i,hlen,he,?_,carry _ hf.1,carry _ hf.2⟩
  intro contracted
  have E : shareClusterCone4 Q w (w * Q.cs.simple i) ↔ cambrianRel4 Q.cs Q.chi w (w * Q.cs.simple i) := by
    apply chamber_cone_rel_of_fan4 Q.cs Q.chi
    · exact ⟨.refl,.symm,.trans⟩
    · exact fan Q.B Q.G Q.M Q.cs Q.chi
  obtain ⟨C,hC,inC,inC'⟩ := E.2 contracted
  have TC := support_subset_of_cone3 Q hC hT rel (inC _ hf.1)
  have card := chamberClusterCard5 Q hC w inC
  let l := chamberPair5 Q w i
  have zero (a) (ha : a ∈ T) : l a = 0 := by
    change form4 Q (grp Q w (simpleRoot i)) (lam Q a) = 0
    rw [he]
    exact hwall a ha
  obtain ⟨a,ha,ha'⟩ := chamberConePositiveRay5 l _ (inC _ (chamberRayMem5 Q w i))
    (by change 0 < chamberPair5 Q w i _; rw [chamberRayPair5,if_pos rfl]; norm_num)
  obtain ⟨b,hb,hb'⟩ := chamberConePositiveRay5 (chamberPair5 Q (w*Q.cs.simple i) i)
    _ (inC' _ (chamberRayMem5 Q _ i)) (by rw [chamberRayPair5,if_pos rfl]; norm_num)
  have opp : chamberPair5 Q (w*Q.cs.simple i) i b = -(l b) := by
    rw [chamberPairSimple5,F16.Glue.geometricForm_simpleRoot_self]
    dsimp [l]
    ring
  have neg : l b < 0 := neg_pos.mp (opp ▸ hb')
  have outA : a ∉ T := fun h => ha'.ne' (zero a h)
  have outB : b ∉ insert a T := fun h => (Finset.mem_insert.mp h).elim
    (fun e => neg.not_ge (e ▸ ha'.le)) (fun h => neg.ne (zero b h))
  have big := Finset.card_le_card (Finset.insert_subset hb (Finset.insert_subset ha TC))
  rw [Finset.card_insert_of_notMem outB,Finset.card_insert_of_notMem outA] at big
  omega

/-- Lemma F for whole cluster facets, with an actual parabolic facet through
each projected point. Both codimensions and both supporting mirrors are explicit. -/
theorem clusterWallProjects (Q : CoxFactor) (L : Finset Q.B) {H : Type} [Group H] [Finite H]
    {N : CoxeterMatrix (↥L)} (s : CoxeterSystem N H) (χ : Bicolouring s) (ι : H →* Q.G)
    (hM : ∀ i j : ↥L, N i j = Q.M i.val j.val) (hs : ∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val)
    (hc : ∀ i : ↥L, χ.colour i = Q.chi.colour i.val) (hrange : ι.range = parabolic Q.cs (↑L))
    (fan : CambrianChamberFan4) (contr : SHARDCONTR) (one : SHARDONE)
    (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (rank : T.card + 1 = Fintype.card Q.B)
    (ρ : ↥L →₀ ℝ) (hρ : ρ ∈ positiveRoots s)
    (wall : ∀ a ∈ T, lam Q a ∈ hyp Q.M (Finsupp.mapDomain Subtype.val ρ))
    (x : Q.B →₀ ℝ) (hx : ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 ≤ t a) ∧ ∑ a ∈ T, t a • a = x) :
    ∃ E ∈ gammaC χ, E.card + 1 = Fintype.card (↥L) ∧
      (∀ b ∈ E, wtLinC17 s χ b ∈ hyp N ρ) ∧
      ∃ t : (↥L →₀ ℝ) → ℝ, (∀ b ∈ E, 0 ≤ t b) ∧ ∑ b ∈ E, t b • b = x.subtypeDomain (· ∈ L) := by
  obtain ⟨π,hπ,_⟩ := parabolicProjection Q L s χ
  obtain ⟨w,i,hlen,hi,hu,hm⟩ := clusterWallCovered Q fan T hT rank _
    (positive_embed4 Q L s ι hM hs hρ) wall x hx
  obtain ⟨a,b,had,sep,hwall,pt⟩ := wallProjects Q L s χ ι hM hs hc hrange contr one π hπ
    ρ hρ w i hlen hi hu _ hm
  obtain ⟨E,hE,hcard,he,cone⟩ := coverInClusterWall s χ fan had sep hwall
  refine ⟨E,hE,hcard,he,cone (x.subtypeDomain (· ∈ L)) ?_⟩
  exact (projectWeight Q L s χ hc π hπ x) ▸ pt

end FanWalls

section SheetModel

open Classical

private theorem realizationCompact {V : Type} [LinearOrder V] (X : Finset (Finset V)) :
    IsCompact (LSTOPK.realize X) := by
  exact X.isCompact_biUnion fun s _ => (s.finite_toSet.image _).isCompact_convexHull _

private theorem blockComplex (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G) :
    IsComplex (Ublk Q F u 1 L b) := by
  have hc := piece_complex Q F u 1
  refine ⟨Finset.mem_filter.mpr ⟨hc.1,1,(parabolic Q.cs ↑L).one_mem,by simp [InSheet]⟩,?_⟩
  intro s hs t ht
  obtain ⟨hS,g,hg,hsheet⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hc.2 s hS t ht,g,hg,fun a ha => hsheet a (ht ha)⟩

/-- For a first block the sheet representatives in the lambda frame are precisely
the parabolic elements, independently of the chosen block representative. -/
theorem firstBlockSheets (Q : CoxFactor) (L : Finset Q.B) (b : Q.G) (hb : IsBlockMin Q L b 1)
    (σ : Finset (AtomOf (CPFVtx Q.B))) :
    InBlock Q L b σ ↔ ∃ p : parabolic Q.cs (↑L), InSheet Q (p.val * (cw Q)⁻¹) σ := by
  obtain ⟨k,hk,he⟩ := hb.1
  let W := parabolic Q.cs (↑L)
  have bEq : b = k⁻¹ * (cw Q)⁻¹ := by
    calc
      b = k⁻¹ * (k*b*cw Q) * (cw Q)⁻¹ := by group
      _ = _ := by rw [←he,mul_one]
  constructor
  · rintro ⟨g,hg,h⟩
    exact ⟨⟨g*k⁻¹,W.mul_mem hg (W.inv_mem hk)⟩,by simpa only [bEq,mul_assoc] using h⟩
  · rintro ⟨p,h⟩
    exact ⟨p.val*k,W.mul_mem p.property hk,by simpa [bEq,mul_assoc] using h⟩

/-- An N-label outside the normal-form parabolic gives a fixed singleton in the
identity sheet. -/
theorem firstCoreContainsColour (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b : Q.G) (hu : u ∈ parabolic Q.cs (↑L)) (hb : IsBlockMin Q L b 1)
    (core : IsCoreBlock Q F u 1 L b 1) : ∀ j, InJ Q F j → j ∈ L := by
  classical
  intro j hj
  by_contra outside
  let a : Q.B →₀ ℝ := -simpleRoot j
  let v := sheetVertex3 Q 1 a
  let A := AtomOf.mk ({v} : Finset _)
  let σ : Finset (AtomOf (CPFVtx Q.B)) := {A}
  have sheet : v.pt = grp Q (1 * (cw Q)⁻¹) (xv Q.chi a) := sheetVertex3_pt Q 1 a
  have vv : v ∈ verts (cpf Q.cs Q.chi) := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).2
    ⟨(F44.Bridge.mem_aPos _ _).2 (.inr ⟨j,rfl⟩),_,sheet⟩
  have fixed : grp Q u (lam Q a) = lam Q a := by
    apply parabolic_fixes Q L _ hu
    intro i hi
    have ne : j ≠ i := fun e => outside (e ▸ hi)
    apply F8.CH.simple_apply_of_form_eq_zero Q.cs
    change projection3_form Q (simpleRoot i) (lam Q a) = 0
    rw [projection3_pairing]
    simp [a,simpleRoot,Finsupp.single_apply,ne]
  have vn : negLabel Q F v.root := ⟨j,hj,rfl⟩
  have pt : v.pt = lam Q a := F16.Glue.geometricRepresentation_one_apply Q.cs _
  have vf : pieceT Q (some F) u 1 v = v := by
    obtain ⟨h1,h2⟩ := vertex_formula Q F u v vv
    simp only [if_pos vn] at h1 h2
    apply F58.ProjApi.cpfvtx_eq h1
    rw [h2,pt]
    exact fixed
  have cpf : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := by
    simpa [σ,A] using (Finset.mem_filter.mp vv).2
  have pieceFace : σ ∈ piece Q (some F) u 1 := by
    apply orbit_of_fixed_singletons (F16.cpf_isComplex _ _) cpf
    intro C hC
    obtain rfl : C = A := Finset.mem_singleton.mp hC
    exact ⟨v,rfl,vf⟩
  have face : σ ∈ Ublk Q F u 1 L b := by
    refine Finset.mem_filter.mpr ⟨pieceFace,(firstBlockSheets Q L b hb σ).2 ⟨1,?_⟩⟩
    intro C hC x hx
    obtain rfl : C = A := Finset.mem_singleton.mp hC
    obtain rfl : x = v := Finset.mem_singleton.mp hx
    exact sheet
  have vertex : A ∈ Ablk Q F u 1 L b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,face,Finset.mem_singleton_self _⟩,
      Finset.singleton_nonempty _,?_⟩
    intro x hx
    obtain rfl : x = v := Finset.mem_singleton.mp hx
    exact ⟨j,hj,rfl⟩
  rw [core.1] at vertex
  exact Finset.notMem_empty _ vertex

set_option maxHeartbeats 1000000 in

theorem firstBlockFaceDescription (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b : Q.G) (hb : IsBlockMin Q L b 1) (core : IsCoreBlock Q F u 1 L b 1)
    (σ : Finset (AtomOf (CPFVtx Q.B))) (hσ : σ ∈ Ublk Q F u 1 L b) :
    let T := (σ.biUnion AtomOf.val).image CPFVtx.root
    T ∈ gammaC Q.chi ∧ (∀ i, InJ Q F i → -simpleRoot i ∉ T) ∧ T.image (partner3 Q F) = T ∧
      ∃ p : parabolic Q.cs (↑L), σ = sheetOrbitFace3 Q F p.val T ∧
        ∀ a ∈ T, grp Q (p.val⁻¹*u*p.val) (lam Q a) = grp Q (Q.chi.prod (jColour F)) (lam Q a) := by
  classical
  intro T
  let S := σ.biUnion AtomOf.val
  let g := pieceT Q (some F) u 1
  obtain ⟨pieceFace,block⟩ := Finset.mem_filter.mp hσ
  obtain ⟨p,sheet⟩ := (firstBlockSheets Q L b hb σ).1 block
  let v := sheetVertex3 Q p.val
  have cpf : S ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp pieceFace).2
  have label (x : CPFVtx Q.B) (hx : x ∈ S) : x = v x.root := by
    obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
    exact F58.ProjApi.cpfvtx_eq rfl ((sheet C hC x hx).trans (sheetVertex3_pt Q p.val _).symm)
  have atom {C : AtomOf (CPFVtx Q.B)} (hC : C ∈ σ) : C.val ∈ atoms (F16.cpf Q.cs Q.chi) g :=
    (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (F18.JoinApi.face_subset_verts _
      (piece_complex Q F u 1) σ pieceFace hC)
  have pair {C : AtomOf (CPFVtx Q.B)} (hC : C ∈ σ) (x : CPFVtx Q.B) (hx : x ∈ C.val) :
      g x ∈ C.val ∧ {x,g x} = C.val := by
    obtain ⟨hC',_,inv,mini⟩ := Finset.mem_filter.mp (atom hC)
    have closed (y : CPFVtx Q.B) (hy : y ∈ C.val) : g y ∈ C.val := inv ▸ Finset.mem_image_of_mem g hy
    have subS := Finset.subset_biUnion_of_mem AtomOf.val hC
    have xx : g (g x) = x := by
      have rootEq := congrArg CPFVtx.root (untwisted_twice Q F u
        (F16.cpf_face_subset_verts Q.cs Q.chi S cpf (subS hx)))
      have hh : (g (g x)).root = x.root := rootEq
      exact (label _ (subS (closed _ (closed _ hx)))).trans ((congrArg v hh).trans (label x (subS hx)).symm)
    have sub : {x,g x} ⊆ C.val := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (closed _ hx))
    exact ⟨closed _ hx,mini _ ((cpf_isComplex Q.cs Q.chi).2 _ hC' _ sub) sub (by simp) (by simp [xx,Finset.pair_comm])⟩
  have hT : T ∈ gammaC Q.chi := rootFace3 cpf
  have avoid (i : Q.B) (hi : InJ Q F i) : -simpleRoot i ∉ T := by
    intro mem
    obtain ⟨x,hx,hr⟩ := Finset.mem_image.mp mem
    obtain ⟨C,hC,hcx⟩ := Finset.mem_biUnion.mp hx
    have gx := fixed_N_label Q F u i hi x hr
    have whole := (pair hC x hcx).2
    have bad : C ∈ Ablk Q F u 1 L b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨σ,hσ,hC⟩,⟨x,hcx⟩,?_⟩
      intro y hy
      rw [←whole] at hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨i,hi,hr⟩
      · obtain rfl := Finset.mem_singleton.mp hy
        exact ⟨i,hi,gx.trans hr⟩
    rw [core.1] at bad
    exact Finset.notMem_empty _ bad
  have spec (x : CPFVtx Q.B) (hx : x ∈ S) :
      (g x).root = partner3 Q F x.root ∧ (g x).pt = -grp Q u x.pt := by
    have hv := F16.cpf_face_subset_verts Q.cs Q.chi S cpf hx
    have notN : ¬ ∃ i, InJ Q F i ∧ x.root = -simpleRoot i := by
      rintro ⟨i,hi,he⟩
      exact avoid i hi (he ▸ Finset.mem_image_of_mem CPFVtx.root hx)
    exact ⟨(lam_partner3 Q F u x hv notN).1,(B_partner Q F u x hv notN).1⟩
  have perm (a) (ha : a ∈ T) : partner3 Q F a ∈ T := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨C,hC,hx'⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_image.mpr ⟨g x,Finset.mem_biUnion.mpr ⟨C,hC,(pair hC x hx').1⟩,(spec x hx).1⟩
  have inv : T.image (partner3 Q F) = T := by
    apply Finset.Subset.antisymm
    · rintro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact perm b hb
    · exact fun a ha => Finset.mem_image.mpr ⟨_,perm a ha,partner3_involutive Q F a⟩
  refine ⟨hT,avoid,(image_decision _ _ _ T).trans inv,p,?_,?_⟩
  · let A (a : Q.B →₀ ℝ) := AtomOf.mk (({a,partner3 Q F a} : Finset _).image v)
    have membership (C) : C ∈ sheetOrbitFace3 Q F p.val T ↔ ∃ a ∈ T, A a = C := by
      simp [sheetOrbitFace3,sheetOrbitPairs3,A,v]
    have atomEq {C} (hc : C ∈ σ) {x} (hx : x ∈ C.val) : A x.root = C := by
      have sx : x ∈ S := Finset.mem_biUnion.mpr ⟨C,hc,hx⟩
      obtain ⟨hxg,hh⟩ := pair hc x hx
      have sg : g x ∈ S := Finset.mem_biUnion.mpr ⟨C,hc,hxg⟩
      have hg : g x = v (partner3 Q F x.root) := (label _ sg).trans (congrArg v (spec x sx).1)
      change AtomOf.mk _ = C
      have eq : ({x.root,partner3 Q F x.root} : Finset _).image v = C.val := by
        rw [Finset.image_insert,Finset.image_singleton,←label x sx,←hg,hh]
      exact congrArg AtomOf.mk eq
    ext C
    constructor
    · intro hc
      obtain ⟨x,hx⟩ := (F16.atoms_spec _ _ _ (atom hc)).2.1
      exact (membership C).2 ⟨x.root,Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨C,hc,hx⟩),atomEq hc hx⟩
    · intro hc
      obtain ⟨a,ha,rfl⟩ := (membership C).1 hc
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
      exact (atomEq hC hx).symm ▸ hC
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨C,hC,hx'⟩ := Finset.mem_biUnion.mp hx
    have gx : g x ∈ S := Finset.mem_biUnion.mpr ⟨C,hC,(pair hC x hx').1⟩
    have pt := congrArg CPFVtx.pt (label _ gx)
    change (g x).pt = grp Q p.val (lam Q (g x).root) at pt
    rw [(spec x hx).1,(spec x hx).2,lam_partner_linear4,map_neg] at pt
    have pt' : x.pt = grp Q p.val (lam Q x.root) := congrArg CPFVtx.pt (label x hx)
    have e := congrArg (grp Q p.val⁻¹) (neg_inj.mp pt)
    rw [pt'] at e
    simpa only [grp,F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply] using e

theorem memFirstCoreBlock (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b : Q.G) (hb : IsBlockMin Q L b 1) (core : IsCoreBlock Q F u 1 L b 1)
    (σ : Finset (AtomOf (CPFVtx Q.B))) :
    σ ∈ Ublk Q F u 1 L b ↔ ∃ p : parabolic Q.cs (↑L), ∃ T ∈ gammaC Q.chi,
      (∀ i, InJ Q F i → -simpleRoot i ∉ T) ∧ T.image (partner3 Q F) = T ∧ σ = sheetOrbitFace3 Q F p.val T ∧
      ∀ a ∈ T, grp Q (p.val⁻¹*u*p.val) (lam Q a) = grp Q (Q.chi.prod (jColour F)) (lam Q a) := by
  classical
  constructor
  · intro h
    obtain ⟨hT,avoid,inv,p,eq,fixed⟩ := firstBlockFaceDescription Q F u L b hb core σ h
    exact ⟨p,_,hT,avoid,inv,eq,fixed⟩
  · rintro ⟨p,T,hT,avoid,inv,rfl,fixed⟩
    have can := sheet_face_of_carrier3 Q F u L p.val p.property T hT
      (fun a ha ⟨i,hi,h⟩ => avoid i hi (h ▸ ha))
      (fun a ha => inv ▸ Finset.mem_image.mpr ⟨a,ha,rfl⟩) fixed
    obtain ⟨face,g,hg,inside⟩ := Finset.mem_filter.mp can
    exact Finset.mem_filter.mpr ⟨face,(firstBlockSheets Q L b hb _).2 ⟨⟨g,hg⟩,inside⟩⟩

/-- The first-block realization is the topological quotient of its parabolic sheets.
Two sheet points are identified precisely when their barycentric coordinates agree. -/
theorem firstBlockSheetQuotient (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b : Q.G) (hb : IsBlockMin Q L b 1) :
    let X := piece Q (some F) u 1
    let S := fun p : parabolic Q.cs (↑L) => X.filter (InSheet Q (p.val * (cw Q)⁻¹))
    let Z := Σ p, LSTOPK.realize (S p)
    Nonempty (Quotient (Setoid.ker (fun z : Z => z.2.val)) ≃ₜ LSTOPK.realize (Ublk Q F u 1 L b)) := by
  intro X S Z
  let U := Ublk Q F u 1 L b
  have cover (a : AtomOf (CPFVtx Q.B) → ℝ) : a ∈ LSTOPK.realize U ↔ ∃ p, a ∈ LSTOPK.realize (S p) := by
    simp only [LSTOPK.realize,Set.mem_iUnion]
    constructor
    · rintro ⟨t,ht,ha⟩
      obtain ⟨htX,hin⟩ := Finset.mem_filter.mp ht
      obtain ⟨p,hp⟩ := (firstBlockSheets Q L b hb t).1 hin
      exact ⟨p,t,Finset.mem_filter.mpr ⟨htX,hp⟩,ha⟩
    · rintro ⟨p,t,ht,ha⟩
      obtain ⟨htX,hp⟩ := Finset.mem_filter.mp ht
      exact ⟨t,Finset.mem_filter.mpr ⟨htX,(firstBlockSheets Q L b hb t).2 ⟨p,hp⟩⟩,ha⟩
  let f (z : Z) : LSTOPK.realize U := ⟨z.2.val,(cover _).2 ⟨z.1,z.2.property⟩⟩
  have cf : Continuous f := continuous_sigma fun p => continuous_subtype_val.subtype_mk _
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨p,hp⟩ := (cover _).1 a.property
    exact ⟨⟨p,⟨a.val,hp⟩⟩,Subtype.ext rfl⟩
  letI (p : parabolic Q.cs (↑L)) : CompactSpace (LSTOPK.realize (S p)) :=
    isCompact_iff_compactSpace.mp (realizationCompact (S p))
  have qm := cf.isClosedMap.isQuotientMap cf sur
  have ker : Setoid.ker f = Setoid.ker (fun z : Z => z.2.val) := by
    ext x y
    exact Subtype.ext_iff
  rw [←ker]
  exact ⟨Topology.IsQuotientMap.homeomorph (f := (⟨f,cf⟩ : C(Z,LSTOPK.realize U))) qm⟩

/-- The overlap condition on a label set in two parabolic sheets is exactly its
pointwise stabilizer on lambda weights. -/
theorem sheetOverlap (Q : CoxFactor) (p q : Q.G) (T : Finset (Q.B →₀ ℝ)) :
    T.image (sheetVertex3 Q p) = T.image (sheetVertex3 Q q) ↔
      ∀ a ∈ T, grp Q (p⁻¹*q) (lam Q a) = lam Q a := by
  classical
  constructor
  · intro h a ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem (sheetVertex3 Q p) ha)
    have root : b = a := congrArg CPFVtx.root he
    subst b
    have pt := congrArg CPFVtx.pt he
    change grp Q q (lam Q a) = grp Q p (lam Q a) at pt
    change vec Q (p⁻¹*q) _ = _
    rw [vec_mul]
    exact (congrArg (grp Q p⁻¹) pt).trans (vec_inv Q p _)
  · intro h
    apply Finset.image_congr
    intro a ha
    apply F58.ProjApi.cpfvtx_eq (show (sheetVertex3 Q p a).root = (sheetVertex3 Q q a).root from rfl)
    change grp Q p (lam Q a) = grp Q q (lam Q a)
    calc
      _ = grp Q p (grp Q (p⁻¹*q) (lam Q a)) := congrArg (grp Q p) (h a ha).symm
      _ = _ := by change vec Q p (vec Q (p⁻¹*q) _) = _; rw [←vec_mul,mul_inv_cancel_left]

/-- Equality of the actual partner-orbit faces in two sheets is exactly
pointwise stabilization of their lambda weights. -/
theorem orbitFaceOverlap (Q : CoxFactor) (F : Refl) (p q : Q.G) (T : Finset (Q.B →₀ ℝ))
    (closed : ∀ a ∈ T, partner3 Q F a ∈ T) :
    sheetOrbitFace3 Q F p T = sheetOrbitFace3 Q F q T ↔
      ∀ a ∈ T, grp Q (p⁻¹*q) (lam Q a) = lam Q a := by
  classical
  let f := partner3 Q F
  let atom (s : Q.G) (a : Q.B →₀ ℝ) := AtomOf.mk (({a,f a} : Finset _).image (sheetVertex3 Q s))
  have spec (s) : sheetOrbitFace3 Q F s T = T.image (atom s) := by
    ext c
    simp [sheetOrbitFace3,sheetOrbitPairs3,atom,f]
  have union (s) : (sheetOrbitFace3 Q F s T).biUnion AtomOf.val = T.image (sheetVertex3 Q s) := by
    rw [spec]
    ext x
    constructor
    · intro h
      obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact Finset.mem_image_of_mem _ ha
      · exact Finset.mem_image_of_mem _ ((Finset.mem_singleton.mp h).symm ▸ closed a ha)
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (atom s) ha,
        Finset.mem_image_of_mem _ (Finset.mem_insert_self a {f a})⟩
  constructor
  · intro eq
    apply (sheetOverlap Q p q T).1
    rw [←union p,←union q,eq]
  · intro fix
    have point (a) (ha : a ∈ T) : sheetVertex3 Q p a = sheetVertex3 Q q a := by
      have singles := (sheetOverlap Q p q {a}).2 (fun b hb => (Finset.mem_singleton.mp hb).symm ▸ fix a ha)
      simpa only [Finset.image_singleton,Finset.singleton_inj] using singles
    rw [spec,spec]
    apply Finset.image_congr
    intro a ha
    apply congrArg AtomOf.mk
    apply Finset.image_congr
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact point _ ha
    · exact point b ((Finset.mem_singleton.mp h).symm ▸ closed a ha)

theorem fixedCarrierCoordinates (Q : CoxFactor) (F : Refl) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (closed : T.image (partner3 Q F) = T) (t : (Q.B →₀ ℝ) → ℝ) :
    (∀ i, ¬ InJ Q F i → (∑ a ∈ T, t a • lam Q a) i = 0) ↔ ∀ a ∈ T, t (partner3 Q F a) = t a := by
  classical
  let f := partner3 Q F
  let d := ∑ a ∈ T, t a • a
  let y := lam Q d
  have ey : (∑ a ∈ T, t a • lam Q a) = y := by
    change _ = lamLin4 Q (∑ a ∈ T, t a • a)
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_smul (lamLin4 Q) _ _).symm
  have coeff : (∑ a ∈ T, t (f a) • a) = f d := by
    have eq : T.image f = T := (image_decision _ _ _ T).trans closed
    calc
      _ = ∑ a ∈ T.image f, t (f a) • a := congrArg (fun S : Finset (Q.B →₀ ℝ) => ∑ a ∈ S, t (f a) • a) eq.symm
      _ = ∑ a ∈ T, t a • f a := by
        rw [Finset.sum_image (fun a _ b _ h => (partner3_involutive Q F).injective h)]
        exact Finset.sum_congr rfl fun a _ => by rw [show f (f a) = a from partner3_involutive Q F a]
      _ = f d := by
        change _ = grp Q (Q.chi.prod (!(jColour F))) (∑ a ∈ T, t a • a)
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => (map_smul (grp Q _) _ _).symm
  have lin : lam Q (f d) = -(grp Q (Q.chi.prod (jColour F)) y) := lam_partner_linear4 Q F d
  rw [ey]
  constructor
  · intro hs
    have hy := (colourAnti_iff Q.cs Q.chi (jColour F) y).2 hs
    change grp Q (Q.chi.prod (jColour F)) y = -y at hy
    rw [hy,neg_neg] at lin
    have eq : f d = d := by
      ext i
      have h := congrArg (projection3_form Q (simpleRoot i)) lin
      change projection3_form Q (simpleRoot i) (lam Q (f d)) = projection3_form Q (simpleRoot i) (lam Q d) at h
      rw [projection3_pairing,projection3_pairing] at h
      cases hc : Q.chi.colour i <;> simp [hc] at h <;> exact h
    have hz : ∑ a : ↥T, (t (f a.val) - t a.val) • a.val = 0 := by
      change (∑ a ∈ T.attach, (t (f a.val) - t a.val) • a.val) = 0
      rw [Finset.sum_attach T (fun a => (t (f a) - t a) • a)]
      simp only [sub_smul,Finset.sum_sub_distrib,coeff,eq,d,sub_self]
    exact fun a ha => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (basis3Roots Q.cs Q.chi T hT)
      (fun a => t (f a.val) - t a.val) hz ⟨a,ha⟩)
  · intro ht
    have eq : f d = d := coeff.symm.trans (Finset.sum_congr rfl fun a ha => by rw [ht a ha])
    rw [eq] at lin
    apply (colourAnti_iff Q.cs Q.chi (jColour F) y).1
    exact (neg_eq_iff_eq_neg.mp lin.symm)

end SheetModel

theorem goodG_homeomorph (topInv : LSTOPK.TOPINV) {V W : Type} [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (hX : IsComplex X) (hY : IsComplex Y)
    (e : Nonempty (LSTOPK.realize X ≃ₜ LSTOPK.realize Y)) : GoodG X ↔ GoodG Y := by
  obtain ⟨he,hd⟩ := topInv V W X Y hX hY e
  have sub (i : ℤ) := (he i).some.toEquiv.subsingleton_congr
  have free := Module.Free.iff_of_equiv ((he (dim Y)).some.toIntLinearEquiv)
  unfold GoodG LowerVanishing
  rw [hd]
  exact and_congr (forall_congr' fun i => imp_congr_right fun _ => sub i) free

/-- The component factors of any standard parabolic normal form are fixed-point-free
and all their untwisted member complexes have (G). -/
theorem componentGoodG (extreme : R_Ext) (Q : CoxFactor) (F : Refl) (L : Finset Q.B)
    {u : Q.G} (hn : IsNF Q L u 1) {H : Type} [Group H] [Finite H] {N : CoxeterMatrix (↥L)}
    (s : CoxeterSystem N H) (χ : Bicolouring s) (ι : H →* Q.G)
    (hM : ∀ i j : ↥L, N i j = Q.M i.val j.val) (hs : ∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val)
    (hrange : ι.range = parabolic Q.cs (↑L)) :
    ∃ (P : ParaPres (↥L) H) (v : ∀ j, (P.Q j).G), F49.ProdApiAuxBlock.PD s χ P ∧
      ι (pelt P v) = u ∧ ∀ j, FixTriv (P.Q j) (v j) 1 1 ∧ GoodG (piece (P.Q j) (some F) (v j) 1) := by
  classical
  obtain ⟨P,hP,hbij,_⟩ := component_presentation s χ
  have hu := hn.2.1
  rw [← hrange] at hu
  obtain ⟨w,hw⟩ := hu
  obtain ⟨v,hv⟩ := hbij.2 w
  have he := (congrArg ι hv).trans hw
  refine ⟨P,v,hP,he,?_⟩
  intro j
  have fix := component_fixTriv Q L s χ ι hM hs P hP v u he hn j
  exact ⟨fix,extreme _ F _ (Or.inl fix)⟩

private theorem freeTop {V : Type} [LinearOrder V] (X : Finset (Finset V)) :
    Module.Free ℤ (homology X (dim X)) := by
  classical
  let n := dim X
  have emp : IsEmpty (faces X (n+1)) := ⟨fun ⟨s,hs⟩ => by
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hs
    have h := Finset.le_sup (f := Finset.card) hs
    simp only [n,dim] at hc
    omega⟩
  letI := emp
  have zero : LinearMap.range (bd X (n+1) n) = ⊥ := LinearMap.range_eq_bot.mpr (by
    apply LinearMap.ext
    intro x
    have h : x = 0 := Subsingleton.elim _ _
    rw [h,map_zero,LinearMap.zero_apply])
  let cyc := LinearMap.ker (bd X n (n-1))
  have eq : (LinearMap.range (bd X (n+1) n)).comap cyc.subtype = ⊥ := by
    rw [zero,Submodule.comap_bot,Submodule.ker_subtype]
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ eq).symm

private theorem lowerJoin {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X) (hY : IsComplex Y)
    (x : LowerVanishing X) (y : LowerVanishing Y) : LowerVanishing (F16.join X Y) := by
  have ⟨hx,ix,_⟩ := F18.resV_spec X hX
  have ⟨hy,iy,_⟩ := F18.resV_spec Y hY
  have h := F5.join_lowerVanishing (resV X) (resV Y) hx hy
    ((F11.simpIso_lowerVanishing _ _ ix).2 x) ((F11.simpIso_lowerVanishing _ _ iy).2 y)
  exact (F11.simpIso_lowerVanishing _ _ (F11.simpIso_join _ _ _ _ hx hy ix iy)).1 h

private theorem splitJoin {n : ℕ} {V : Fin (n+1) → Type} [∀ i, LinearOrder (V i)]
    (X : ∀ i, Finset (Finset (V i))) (hX : ∀ i, IsComplex (X i)) :
    SimpIso (F16.join (X 0) (joinF fun j : Fin n => X j.succ)) (joinF X) := by
  classical
  let T := (Σₗ j : Fin n, V j.succ)
  let f (p : V 0 ⊕ₗ T) : Σₗ i, V i := (ofLex p).elim
    (fun a => toLex ⟨0,a⟩) (fun b => toLex ⟨(ofLex b).1.succ,(ofLex b).2⟩)
  let g (q : Σₗ i, V i) : V 0 ⊕ₗ T :=
    Fin.cases (motive := fun i => V i → V 0 ⊕ₗ T)
      (fun a => toLex (Sum.inl a)) (fun j b => toLex (Sum.inr (toLex ⟨j,b⟩ : T))) (ofLex q).1 (ofLex q).2
  let e : (V 0 ⊕ₗ T) ≃ (Σₗ i, V i) := {
    toFun := f
    invFun := g
    left_inv := fun p => by
      apply F2.JoinLinks.lex_cases (P := fun r => g (f r) = r) _ _ p
      · intro a; rfl
      · rintro ⟨j,b⟩; rfl
    right_inv := fun ⟨i,a⟩ => by
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl }
  let Y := joinF fun j : Fin n => X j.succ
  have hY := joinF_isComplex (fun j : Fin n => X j.succ) (fun j => hX j.succ)
  have mem (u : Finset (V 0 ⊕ₗ T)) : u ∈ F16.join (X 0) Y ↔ u.map e.toEmbedding ∈ joinF X := by
    change u ∈ F2.join (X 0) Y ↔ _
    rw [F2.JoinLinks.mem_join_iff,F45.Fibre.mem_joinF_iff_fib]
    have at0 : F45.Fibre.fib 0 (u.map e.toEmbedding) = F2.joinL u := by
      ext a
      rw [F45.Fibre.mem_fib,F2.JoinLinks.mem_joinL]
      change e.toEmbedding (toLex (Sum.inl a)) ∈ u.map e.toEmbedding ↔ _
      exact Finset.mem_map' e.toEmbedding
    have atS (j : Fin n) : F45.Fibre.fib j.succ (u.map e.toEmbedding) =
        F45.Fibre.fib j (F2.joinR u) := by
      ext a
      rw [F45.Fibre.mem_fib,F45.Fibre.mem_fib,F2.JoinLinks.mem_joinR]
      change e.toEmbedding (toLex (Sum.inr (toLex ⟨j,a⟩ : T))) ∈ u.map e.toEmbedding ↔ _
      exact Finset.mem_map' e.toEmbedding
    rw [F45.Fibre.mem_joinF_iff_fib]
    constructor
    · intro h j
      induction j using Fin.cases with
      | zero => rw [at0]; exact h.1
      | succ j => rw [atS]; exact h.2 j
    · intro h
      exact ⟨at0 ▸ h 0,fun j => atS j ▸ h j.succ⟩
  apply F11.SIJoin.simpIso_of_emb F11.Iso.siFacts e.toEmbedding _ _
    (F2.JoinLinks.isComplex_join' _ _ (hX 0) hY)
  intro t
  constructor
  · intro ht
    have back : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
      ext v
      simp only [Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
    exact ⟨_,(mem _).2 (by rwa [back]),back⟩
  · rintro ⟨u,hu,rfl⟩; exact (mem u).1 hu

/-- A finite family of finite complexes on arbitrary ordered vertex types preserves
(G) under join, including the empty family. -/
theorem goodG_joinF (n : ℕ) (V : Fin n → Type) [∀ i, LinearOrder (V i)]
    (X : ∀ i, Finset (Finset (V i))) (hX : ∀ i, IsComplex (X i)) (hG : ∀ i, GoodG (X i)) :
    GoodG (joinF X) := by
  classical
  induction n with
  | zero =>
    have he : joinF X = {∅} := by
      ext t
      have ht : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun ⟨j,_⟩ => j.elim0)
      subst t
      simp [F18.mem_joinF_iff]
    rw [he]
    exact ⟨F5.CC.empty_complex_lowerVanishing.2,freeTop _⟩
  | succ n ih =>
    have hY := joinF_isComplex (fun j : Fin n => X j.succ) (fun j => hX j.succ)
    have hy := ih (fun j => V j.succ) (fun j => X j.succ) (fun j => hX j.succ) (fun j => hG j.succ)
    exact ⟨(F11.simpIso_lowerVanishing _ _ (splitJoin X hX)).1 (lowerJoin _ _ (hX 0) hY (hG 0).1 hy.1),freeTop _⟩

/-- The actual orbit complex of the parabolic member in the product chart has (G). -/
theorem parabolicMemberGoodG (extreme : R_Ext) (Q : CoxFactor) (F : Refl) (L : Finset Q.B)
    {u : Q.G} (hn : IsNF Q L u 1) {H : Type} [Group H] [Finite H] {N : CoxeterMatrix (↥L)}
    (s : CoxeterSystem N H) (χ : Bicolouring s) (ι : H →* Q.G)
    (hM : ∀ i j : ↥L, N i j = Q.M i.val j.val) (hs : ∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val)
    (hrange : ι.range = parabolic Q.cs (↑L)) (v : H) (hv : ι v = u) (hinj : Function.Injective ι) :
    GoodG (orbitC (cpf s χ) (restrictedAction s χ v (jColour F))) := by
  obtain ⟨P,vs,hP,he,hcomp⟩ := componentGoodG extreme Q F L hn s χ ι hM hs hrange
  have hK (j : Fin P.r) := piece_complex (P.Q j) F (vs j) 1
  have good := goodG_joinF P.r _ _ hK (fun j => (hcomp j).2)
  rw [← hinj (he.trans hv.symm)]
  obtain ⟨hb,hf⟩ := joint_chart F P hP vs
  have iso := F18.JoinApi.simpIso_of_bijOn _ _ (F18.JoinApi.face_subset_verts _ (joinF_isComplex _ hK))
    (F18.JoinApi.face_subset_verts _ (orbitC_isComplex _ _ (cpf_isComplex s χ))) _
    (fun _ h => hb.mapsTo h) (fun _ h _ h' he => hb.injOn h h' he) (fun _ h => hb.surjOn h) hf
  exact ⟨(F11.simpIso_lowerVanishing _ _ iso).1 good.1,freeTop _⟩

theorem firstGood_of_realizations (extreme : R_Ext) (topInv : LSTOPK.TOPINV)
    (compare : ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G),
      IsNF Q L u 1 → Mixed Q u 1 → IsBlockMin Q L b 1 → IsCoreBlock Q F u 1 L b 1 →
      (∀ j, InJ Q F j → j ∈ L) → ∀ {H : Type} [Group H] [Finite H] {N : CoxeterMatrix (↥L)}
      (s : CoxeterSystem N H) (χ : Bicolouring s) (ι : H →* Q.G),
      (∀ i j : ↥L, N i j = Q.M i.val j.val) → (∀ i : ↥L, χ.colour i = Q.chi.colour i.val) →
      (∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val) → Function.Injective ι →
      ι.range = parabolic Q.cs (↑L) → ∀ v : H, ι v = u →
      Nonempty (LSTOPK.realize (Ublk Q F u 1 L b) ≃ₜ
        LSTOPK.realize (orbitC (cpf s χ) (restrictedAction s χ v (jColour F))))) : FirstGood := by
  intro Q F u L hn mix b hb core
  obtain ⟨H,inst,N,s,χ,ι,hm,hc,hs,hi,hr⟩ := parabolic_presentation22 Q L
  letI : Finite H := Finite.of_injective ι hi
  obtain ⟨v,hv⟩ : u ∈ ι.range := hr ▸ hn.2.1
  have e := compare Q F u L b hn mix hb core (firstCoreContainsColour Q F u L b hn.2.1 hb core)
    s χ ι hm hc hs hi hr v hv
  exact (goodG_homeomorph topInv (blockComplex Q F u L b) (orbitC_isComplex _ _ (cpf_isComplex s χ)) e).2
    (parabolicMemberGoodG extreme Q F L hn s χ ι hm hs hr v hv hi)

end HXLD7Aux

namespace LSLD7M

open F1 F16 F18 HXT486 HXRF HXRF.U22tAux

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- `∑ i, y i ^ 2 = 1`. -/
def sph {B : Type} [Fintype B] (y : B → ℝ) : Prop :=
  ∑ i, y i ^ 2 = 1

/-- `y` is in the relative interior of the λ-cone `C_T = pos {λ_a : a ∈ T}` of the factor `Q`. -/
def LamRelU (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (y : Q.B → ℝ) : Prop :=
  ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) ∧ ⇑(∑ a ∈ T, t a • lam Q a) = y

/-- `T` is an admissible `F`-invariant B-face at the frame `p` of the first block of the member with `u`:
a nonempty cluster, no N-label `-α_j` (`j ∈ J`), closed under the partner map, and `v_p λ_a = c_J λ_a` on `T`. -/
def AdmU (Q : CoxFactor) (F : Refl) (u p : Q.G) (T : Finset (Q.B →₀ ℝ)) : Prop :=
  T ∈ gammaC Q.chi ∧ T.Nonempty ∧ (∀ i, InJ Q F i → -simpleRoot i ∉ T) ∧ T.image (partner3 Q F) = T ∧
    ∀ a ∈ T, grp Q (p⁻¹ * u * p) (lam Q a) = grp Q (Q.chi.prod (jColour F)) (lam Q a)

/-- The points `y` over the frame `p` in `Z`: -/
def PtU (Q : CoxFactor) (F : Refl) (u p : Q.G) (y : Q.B → ℝ) : Prop :=
  sph y ∧ (∀ i, ¬ InJ Q F i → y i = 0) ∧ ∃ T, AdmU Q F u p T ∧ LamRelU Q T y

/-- The generating relation of `~` on `Z`: `(p, y) ~ (p h, y)` with `h` fixing the `λ_a` of the carrier cluster. -/
def RelU (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (x x' : Σ p : ↥(parabolic Q.cs (↑L)), {y : Q.B → ℝ // PtU Q F u p.val y}) : Prop :=
  x.2.val = x'.2.val ∧ ∃ T ∈ gammaC Q.chi, LamRelU Q T x.2.val ∧
    ∀ a ∈ T, grp Q (x.1.val⁻¹ * x'.1.val) (lam Q a) = lam Q a

/-- `|U_first| ≅ Z / ~`. -/
def MODEL_U : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G),
    IsNF Q L u 1 → Mixed Q u 1 → IsBlockMin Q L b 1 → IsCoreBlock Q F u 1 L b 1 →
      (∀ j, InJ Q F j → j ∈ L) →
        Nonempty (LSTOPK.realize (Ublk Q F u 1 L b) ≃ₜ Quot (RelU Q F u L))

section ParabolicModel

variable {B H : Type} [Fintype B] [Group H] [Finite H] {N : CoxeterMatrix B}

/-- `λ^L_a = c_w^L x^L_a` for the Coxeter system `s` with colouring `χ`. -/
noncomputable def LamK (s : CoxeterSystem N H) (χ : Bicolouring s) (a : B →₀ ℝ) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation s (χ.prod false) (xv χ a)

/-- `y` is in the relative interior of the `λ^L`-cone of `D`. -/
def LamRelK (s : CoxeterSystem N H) (χ : Bicolouring s) (D : Finset (B →₀ ℝ)) (y : B → ℝ) : Prop :=
  ∃ t : (B →₀ ℝ) → ℝ, (∀ a ∈ D, 0 < t a) ∧ ⇑(∑ a ∈ D, t a • LamK s χ a) = y

/-- `D` is an `F_L`-invariant B-face of `Q_L` at the frame `p` with `c_J v_p` fixing its `λ^L`-cone
(`c` = the colour of `J`). -/
def AdmK (s : CoxeterSystem N H) (χ : Bicolouring s) (c : Bool) (v p : H) (D : Finset (B →₀ ℝ)) : Prop :=
  D ∈ gammaC χ ∧ D.Nonempty ∧ (∀ i, χ.colour i = c → -simpleRoot i ∉ D) ∧
    D.image (fun a => F16.CoxeterSystem.geometricRepresentation s (χ.prod (!c)) a) = D ∧
    ∀ a ∈ D, F16.CoxeterSystem.geometricRepresentation s (p⁻¹ * v * p) (LamK s χ a) =
      F16.CoxeterSystem.geometricRepresentation s (χ.prod c) (LamK s χ a)

/-- The points of `Z_L` over the frame `p`. -/
def PtK (s : CoxeterSystem N H) (χ : Bicolouring s) (c : Bool) (v p : H) (y : B → ℝ) : Prop :=
  sph y ∧ (∀ i, χ.colour i ≠ c → y i = 0) ∧ ∃ D, AdmK s χ c v p D ∧ LamRelK s χ D y

/-- The generating relation of `~_L` on `Z_L`. -/
def RelK (s : CoxeterSystem N H) (χ : Bicolouring s) (c : Bool) (v : H)
    (x x' : Σ p : H, {y : B → ℝ // PtK s χ c v p y}) : Prop :=
  x.2.val = x'.2.val ∧ ∃ D ∈ gammaC χ, LamRelK s χ D x.2.val ∧
    ∀ a ∈ D, F16.CoxeterSystem.geometricRepresentation s (x.1⁻¹ * x'.1) (LamK s χ a) = LamK s χ a

end ParabolicModel

/-- for the standard parabolic `Q_L` of a member in normal form, presented by
a Coxeter system `s` on `L` with the restricted colouring and an injective `ι` onto `Q_L`, and `v` with `ι v = u`:
`|K_(Q_L)(F, v)| ≅ Z_L / ~_L`. -/
def MODEL_K : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B),
    IsNF Q L u 1 → Mixed Q u 1 → (∀ j, InJ Q F j → j ∈ L) →
      ∀ {H : Type} [Group H] [Finite H] {N : CoxeterMatrix (↥L)}
        (s : CoxeterSystem N H) (χ : Bicolouring s) (ι : H →* Q.G),
        (∀ i j : ↥L, N i j = Q.M i.val j.val) → (∀ i : ↥L, χ.colour i = Q.chi.colour i.val) →
        (∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val) → Function.Injective ι →
        ι.range = parabolic Q.cs (↑L) → ∀ v : H, ι v = u →
          Nonempty (LSTOPK.realize (orbitC (cpf s χ) (restrictedAction s χ v (jColour F))) ≃ₜ
            Quot (RelK s χ (jColour F) v))

def UNIT_LD7MODEL : Prop :=
  MODEL_U ∧ MODEL_K

end LSLD7M

namespace HXLD7MAux

open F1 F16 F18 HXT486 HXRF HXRF.U22tAux HXLD7Aux LSLD7M

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

open Classical

/-- The nonempty faces of the block are precisely the admissible orbit faces. -/
theorem nonemptyFace_iff_admU (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b : Q.G) (hb : IsBlockMin Q L b 1) (core : IsCoreBlock Q F u 1 L b 1)
    (σ : Finset (AtomOf (CPFVtx Q.B))) :
    σ ∈ Ublk Q F u 1 L b ∧ σ.Nonempty ↔
      ∃ p : parabolic Q.cs (↑L), ∃ T, AdmU Q F u p.val T ∧ σ = sheetOrbitFace3 Q F p.val T := by
  have ne (p : Q.G) (T : Finset (Q.B →₀ ℝ)) :
      (sheetOrbitFace3 Q F p T).Nonempty ↔ T.Nonempty := by
    simp [sheetOrbitFace3, sheetOrbitPairs3]
  rw [memFirstCoreBlock Q F u L b hb core]
  constructor
  · rintro ⟨⟨p,T,hT,hN,hP,rfl,hfix⟩,hn⟩
    exact ⟨p,T,⟨hT,(ne p T).1 hn,hN,hP,hfix⟩,rfl⟩
  · rintro ⟨p,T,⟨hT,hn,hN,hP,hfix⟩,rfl⟩
    exact ⟨⟨p,T,hT,hN,hP,rfl,hfix⟩,(ne p T).2 hn⟩

section Weights

variable {B H : Type} [Fintype B] [Group H] [Finite H] {N : CoxeterMatrix B}
  (s : CoxeterSystem N H) (χ : Bicolouring s)

private theorem weight_inj : Function.Injective (wtLinC17 s χ) := by
  intro a b h
  ext i
  have e := congrArg (F16.CoxeterMatrix.geometricForm N (simpleRoot i)) h
  change F16.CoxeterMatrix.geometricForm N (simpleRoot i) (LamK s χ a) =
    F16.CoxeterMatrix.geometricForm N (simpleRoot i) (LamK s χ b) at e
  simp only [LamK, chamber_simple_pair_c17] at e
  cases h : χ.colour i <;> simp [h] at e <;> linarith

/-- The lambda vectors of a cluster in any of the presenting systems are independent. -/
theorem lambdaIndependent (D : Finset (B →₀ ℝ)) (hD : D ∈ gammaC χ) :
    LinearIndependent ℝ (fun a : ↥D => LamK s χ a.val) :=
  (basis3Roots s χ D hD).map' (wtLinC17 s χ)
    (LinearMap.ker_eq_bot.mpr (weight_inj s χ))

/-- Strictly positive lambda coordinates specify a unique carrier, including in reducible systems. -/
theorem lamRelK_carrier_unique {D E : Finset (B →₀ ℝ)} {y : B → ℝ}
    (hD : D ∈ gammaC χ) (hE : E ∈ gammaC χ)
    (h : LamRelK s χ D y) (k : LamRelK s χ E y) : D = E := by
  obtain ⟨t,ht,et⟩ := h
  obtain ⟨r,hr,er⟩ := k
  apply basis3Unique s χ hD hE t r ht hr rfl
  apply weight_inj s χ
  simp only [map_sum, map_smul]
  exact DFunLike.coe_injective (er.trans et.symm)

/-- The coefficients of any lambda sum on one face are unique on that face. -/
theorem lambdaCoordinates_unique {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ)
    (t r : (B →₀ ℝ) → ℝ)
    (h : ∑ a ∈ D, t a • LamK s χ a = ∑ a ∈ D, r a • LamK s χ a) :
    ∀ a ∈ D, t a = r a := by
  have hz : ∑ a : ↥D, (t a.val - r a.val) • LamK s χ a.val = 0 := by
    change (∑ a ∈ D.attach, (t a.val - r a.val) • LamK s χ a.val) = 0
    rw [Finset.sum_attach D (fun a => (t a - r a) • LamK s χ a)]
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  intro a ha
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (lambdaIndependent s χ D hD) _ hz ⟨a,ha⟩)

end Weights

/-- On the carrier of a model point the generating relation is precisely equality of orbit faces. -/
theorem relU_iff_orbitFace_eq (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B)
    (x z : Σ p : ↥(parabolic Q.cs (↑L)), {y : Q.B → ℝ // PtU Q F u p.val y})
    {T : Finset (Q.B →₀ ℝ)} (hT : AdmU Q F u x.1.val T) (hy : LamRelU Q T x.2.val) :
    RelU Q F u L x z ↔ x.2.val = z.2.val ∧
      sheetOrbitFace3 Q F x.1.val T = sheetOrbitFace3 Q F z.1.val T := by
  have closed (a) (ha : a ∈ T) : partner3 Q F a ∈ T :=
    hT.2.2.2.1 ▸ Finset.mem_image_of_mem (partner3 Q F) ha
  rw [orbitFaceOverlap Q F _ _ T closed]
  constructor
  · rintro ⟨eq,D,hD,hd,hfix⟩
    have e := lamRelK_carrier_unique Q.cs Q.chi hD hT.1 hd hy
    exact ⟨eq,e ▸ hfix⟩
  · rintro ⟨eq,hfix⟩
    exact ⟨eq,T,hT.1,hy,hfix⟩

section Radial

variable {I B : Type} [Fintype I] [Fintype B]

noncomputable def radius (y : B → ℝ) : ℝ := Real.sqrt (∑ j, y j ^ 2)

noncomputable def radial (y : B → ℝ) : B → ℝ := (radius y)⁻¹ • y

private theorem radius_pos {y : B → ℝ} (hy : y ≠ 0) : 0 < radius y := by
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  exact Real.sqrt_pos.2 (Finset.sum_pos' (fun i _ => sq_nonneg (y i))
    ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩)

private theorem radial_sph {y : B → ℝ} (hy : y ≠ 0) : sph (radial y) := by
  have h := Real.sq_sqrt (Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (y j)))
  change radius y ^ 2 = _ at h
  simp only [sph,radial,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← h,inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (radius_pos hy).ne')

private theorem radial_of_sph {y : B → ℝ} (hy : sph y) : radial y = y := by
  simp [radial,radius,show ∑ j, y j ^ 2 = 1 from hy]

private theorem radial_pos_smul {c : ℝ} (hc : 0 < c) (y : B → ℝ) :
    radial (c • y) = radial y := by
  have h : radius (c • y) = c * radius y := by
    simp [radius,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  rw [radial,h,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
  rfl

private theorem continuousAt_radial {y : B → ℝ} (hy : y ≠ 0) : ContinuousAt radial y := by
  have hc : Continuous (radius (B := B)) := by unfold radius; fun_prop
  exact (hc.continuousAt.inv₀ (radius_pos hy).ne').smul continuousAt_id

/-- A radial chart for any independent family: -/
theorem radialSimplex (v : I → B → ℝ) (li : LinearIndependent ℝ v) :
    ∃ e : stdSimplex ℝ I ≃ₜ {y : B → ℝ // sph y ∧
        ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i • v i = y},
      ∀ t, (e t).val = radial (∑ i, t.val i • v i) := by
  let f (t : I → ℝ) : B → ℝ := ∑ i, t i • v i
  have scale (c : ℝ) (t : I → ℝ) : f (c • t) = c • f t := by
    simp only [f,Finset.smul_sum,smul_smul,Pi.smul_apply,smul_eq_mul]
  have inj : Function.Injective f := by
    intro t r h
    have hz : ∑ i, (t i - r i) • v i = 0 := by
      simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h
    exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ hz i)
  have f0 : f 0 = 0 := by simp [f]
  have nz (t : stdSimplex ℝ I) : f t.val ≠ 0 := by
    intro h
    have z := inj (h.trans f0.symm)
    have hs := t.property.2
    simp [z] at hs
  let g (t : stdSimplex ℝ I) : {y : B → ℝ // sph y ∧
        ∃ r : I → ℝ, (∀ i, 0 ≤ r i) ∧ ∑ i, r i • v i = y} :=
    ⟨radial (f t.val),radial_sph (nz t),
      (radius (f t.val))⁻¹ • t.val,fun i => mul_nonneg (inv_nonneg.mpr (radius_pos (nz t)).le) (t.property.1 i),
      scale _ _⟩
  have hinj : Function.Injective g := by
    intro t r he
    have eq := congrArg Subtype.val he
    change (radius (f t.val))⁻¹ • f t.val = (radius (f r.val))⁻¹ • f r.val at eq
    rw [←scale,←scale] at eq
    have coeff := inj eq
    have sums := congrArg (fun w : I → ℝ => ∑ i, w i) coeff
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,t.property.2,r.property.2,mul_one] at sums
    rw [sums] at coeff
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (inv_ne_zero (radius_pos (nz r)).ne') (congrFun coeff i)
  have hsur : Function.Surjective g := by
    rintro ⟨y,hy,t,hn,et⟩
    have pos : ∃ i, 0 < t i := by
      by_contra! h
      have z : t = 0 := funext fun i => le_antisymm (h i) (hn i)
      have yz : y = 0 := (show f t = y from et).symm.trans (z ▸ f0)
      simpa [sph,yz] using hy
    let m := ∑ i, t i
    have hm : 0 < m := Finset.sum_pos' (fun i _ => hn i) (by simpa using pos)
    let w := m⁻¹ • t
    have hw : w ∈ stdSimplex ℝ I := by
      refine ⟨fun i => mul_nonneg (inv_pos.mpr hm).le (hn i),?_⟩
      change ∑ i, m⁻¹ * t i = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hm.ne'
    refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
    change radial (f (m⁻¹ • t)) = y
    rw [scale,radial_pos_smul (inv_pos.mpr hm),show f t = y from et,radial_of_sph hy]
  have hc : Continuous (fun t : stdSimplex ℝ I => f t.val) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    change Continuous (radial ∘ (fun t : stdSimplex ℝ I => f t.val))
    exact continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_radial (nz t)).comp (f := fun t : stdSimplex ℝ I => f t.val) hc.continuousAt
  exact ⟨@Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ (Equiv.ofBijective g ⟨hinj,hsur⟩) cg,
    fun _ => rfl⟩

end Radial

section OrbitCells

variable {I J B : Type} [Fintype I] [Fintype J] [DecidableEq J]

private noncomputable def fibreRay (π : I → J) (v : I → B → ℝ) (j : J) : B → ℝ :=
  ∑ i, if π i = j then v i else 0

private theorem fibreRay_sum (π : I → J) (v : I → B → ℝ) (t : J → ℝ) :
    ∑ j, t j • fibreRay π v j = ∑ i, t (π i) • v i := by
  simp only [fibreRay,Finset.smul_sum,smul_ite,smul_zero]
  rw [Finset.sum_comm]
  simp

private theorem fibreRay_independent (π : I → J) (onto : Function.Surjective π)
    (v : I → B → ℝ) (li : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fibreRay π v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro t ht j
  rw [fibreRay_sum] at ht
  obtain ⟨i,rfl⟩ := onto j
  exact Fintype.linearIndependent_iff.mp li (t ∘ π) ht i

end OrbitCells

namespace Geometry

/-- The chart construction only uses a finite coloured Coxeter system. -/
structure ColouredDiagram where
  B : Type
  [instFintype : Fintype B]
  [instDecEq : DecidableEq B]
  M : CoxeterMatrix B
  G : Type
  [instGroup : Group G]
  [instFinite : Finite G]
  cs : CoxeterSystem M G
  chi : Bicolouring cs

attribute [local instance] ColouredDiagram.instFintype ColouredDiagram.instDecEq ColouredDiagram.instGroup ColouredDiagram.instFinite

variable (Q : ColouredDiagram)
noncomputable abbrev grp := F16.CoxeterSystem.geometricRepresentation Q.cs
noncomputable abbrev lam := LamK Q.cs Q.chi
abbrev InJ (F : Refl) (a : Q.B) := Q.chi.colour a = jColour F
noncomputable abbrev partner3 (F : Refl) := grp Q (Q.chi.prod (!(jColour F)))
noncomputable abbrev sheetVertex3 (p : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B := ⟨a,grp Q p (lam Q a)⟩
noncomputable abbrev sheetOrbitPairs3 (F : Refl) (T : Finset (Q.B →₀ ℝ)) :=
  T.image (fun a => ({a,partner3 Q F a} : Finset _))
noncomputable abbrev sheetOrbitFace3 (F : Refl) (p : Q.G) (T : Finset (Q.B →₀ ℝ)) :=
  (sheetOrbitPairs3 Q F T).image (fun A => AtomOf.mk (A.image (sheetVertex3 Q p)))
abbrev AdmU (F : Refl) := AdmK Q.cs Q.chi (jColour F)
abbrev PtU (F : Refl) := PtK Q.cs Q.chi (jColour F)
abbrev LamRelU := LamRelK Q.cs Q.chi

private theorem adm_image {F : Refl} {u p : Q.G} {T : Finset (Q.B →₀ ℝ)} (h : AdmU Q F u p T) :
    T.image (partner3 Q F) = T := (image_decision _ _ _ T).trans h.2.2.2.1

private theorem partner3_involutive (F : Refl) : Function.Involutive (partner3 Q F) := by
  intro a
  change grp Q _ (grp Q _ a) = a
  rw [grp,←F16.Glue.geometricRepresentation_mul_apply,F44.Bridge.prod_mul_self,
    F16.Glue.geometricRepresentation_one_apply]

private theorem partner_weight (F : Refl) (a : Q.B →₀ ℝ) :
    lam Q (partner3 Q F a) = -(grp Q (Q.chi.prod (jColour F)) (lam Q a)) := by
  apply sub_eq_zero.mp
  apply F58.BaseApi.form_eq_zero Q.cs
  intro i
  have h := halfTranspose5 Q.cs Q.chi (!(jColour F)) (simpleRoot i) a
  rw [Bool.not_not,sig5_weight,sig5_weight,
      F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi _) _ _] at h
  rw [map_sub,map_neg,sub_eq_zero]
  exact h

private theorem fixedCarrierCoordinates (F : Refl) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (closed : T.image (partner3 Q F) = T) (t : (Q.B →₀ ℝ) → ℝ) :
    (∀ i, ¬ InJ Q F i → (∑ a ∈ T, t a • lam Q a) i = 0) ↔ ∀ a ∈ T, t (partner3 Q F a) = t a := by
  let f := partner3 Q F
  let y := ∑ a ∈ T, t a • lam Q a
  have eq : (∑ a ∈ T, t (f a) • lam Q a) = -(grp Q (Q.chi.prod (jColour F)) y) := by
    calc
      _ = ∑ a ∈ T.image f, t (f a) • lam Q a := congrArg
        (fun S : Finset (Q.B →₀ ℝ) => ∑ a ∈ S, t (f a) • lam Q a) closed.symm
      _ = ∑ a ∈ T, t a • lam Q (f a) := by
        rw [Finset.sum_image (fun a _ b _ h => (partner3_involutive Q F).injective h)]
        exact Finset.sum_congr rfl fun a _ => by rw [show f (f a) = a from partner3_involutive Q F a]
      _ = _ := by simp only [f,partner_weight,smul_neg,Finset.sum_neg_distrib,y,map_sum,map_smul]
  constructor
  · intro h
    have anti := (colourAnti_iff Q.cs Q.chi (jColour F) y).2 h
    change grp Q (Q.chi.prod (jColour F)) y = -y at anti
    rw [anti,neg_neg] at eq
    exact lambdaCoordinates_unique Q.cs Q.chi hT _ _ eq
  · intro h
    have e : (∑ a ∈ T, t (f a) • lam Q a) = y :=
      Finset.sum_congr rfl fun a ha => by rw [show t (f a) = t a from h a ha]
    exact (colourAnti_iff Q.cs Q.chi (jColour F) y).1 (neg_eq_iff_eq_neg.mp (eq.symm.trans e))

private theorem cpf_sheet (A : Finset (CPFVtx Q.B)) :
    A ∈ cpf Q.cs Q.chi ↔ ∃ p : Q.G, ∃ T ∈ gammaC Q.chi, A = T.image (sheetVertex3 Q p) := by
  let c := Q.chi.prod false
  have cv (p : Q.G) (a : Q.B →₀ ℝ) :
      grp Q (p*c) (xv Q.chi a) = (sheetVertex3 Q p a).pt :=
    F16.Glue.geometricRepresentation_mul_apply _ _ _ _
  have cq (p : Q.G) : p*c*c = p := by rw [mul_assoc,F44.Bridge.prod_mul_self,mul_one]
  rw [F44.Bridge.mem_cpf_iff]
  constructor
  · rintro ⟨T,hT,w,hw⟩
    refine ⟨w*c,T,hT,Finset.ext fun x => ?_⟩
    rw [hw,Finset.mem_image]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    have eq := cv (w*c) a
    rw [cq] at eq
    exact iff_of_eq (congrArg (· = x) (F58.ProjApi.cpfvtx_eq rfl eq))
  · rintro ⟨p,T,hT,rfl⟩
    refine ⟨T,hT,p*c,fun x => ?_⟩
    rw [Finset.mem_image]
    exact exists_congr fun a => and_congr_right fun _ =>
      iff_of_eq (congrArg (· = x) (F58.ProjApi.cpfvtx_eq rfl (cv p a).symm))

private theorem face_of_adm (F : Refl) (u p : Q.G) {T : Finset (Q.B →₀ ℝ)} (hT : AdmU Q F u p T) :
    sheetOrbitFace3 Q F p T ∈ orbitC (cpf Q.cs Q.chi) (restrictedAction Q.cs Q.chi u (jColour F)) := by
  let g := restrictedAction Q.cs Q.chi u (jColour F)
  let v := sheetVertex3 Q p
  let f := partner3 Q F
  let atom (a : Q.B →₀ ℝ) : AtomOf (CPFVtx Q.B) := ⟨{v a,v (f a)}⟩
  have image : sheetOrbitFace3 Q F p T = T.image atom := by
    ext C; simp [sheetOrbitFace3,sheetOrbitPairs3,atom,v,f]
  have inv : T.image f = T := (image_decision _ _ _ T).trans hT.2.2.2.1
  have cl (a) (ha : a ∈ T) : f a ∈ T := inv ▸ Finset.mem_image_of_mem _ ha
  have cpfT := (cpf_sheet Q _).2 ⟨p,T,hT.1,rfl⟩
  have act (a) (ha : a ∈ T) : g (v a) = v (f a) := by
    have hn : ¬ colourNegative Q.chi.colour (jColour F) a :=
      fun ⟨i,hi,he⟩ => hT.2.2.1 i hi (he ▸ ha)
    have move : grp Q u (grp Q p (lam Q a)) = grp Q p (grp Q (p⁻¹*u*p) (lam Q a)) := by
      simp only [grp,←F16.Glue.geometricRepresentation_mul_apply,mul_inv_cancel_left]
      rw [←mul_assoc,mul_inv_cancel_left]
    apply F58.ProjApi.cpfvtx_eq
    · simp [g,restrictedAction,v,sheetVertex3,hn,f]
    · change (restrictedAction Q.cs Q.chi u (jColour F) (sheetVertex3 Q p a)).pt = grp Q p (lam Q (partner3 Q F a))
      simp only [restrictedAction,sheetVertex3,if_neg hn,partner_weight,map_neg]
      exact congrArg Neg.neg (move.trans (congrArg (grp Q p) (hT.2.2.2.2 a ha)))
  have union : (T.image atom).biUnion AtomOf.val = T.image v := by
    ext x
    constructor
    · intro hx
      obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact Finset.mem_image_of_mem _ ha
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_image_of_mem _ (cl _ ha)
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨atom a,Finset.mem_image_of_mem _ ha,Finset.mem_insert_self _ _⟩
  rw [image]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,union ▸ cpfT⟩
  intro C hC
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
  have back : g (v (f a)) = v a := (act _ (cl _ ha)).trans (congrArg v (partner3_involutive Q F a))
  exact Finset.mem_map.mpr ⟨_,pair_atom3 (act _ ha) back ((cpf_isComplex Q.cs Q.chi).2 _ cpfT _
    (Finset.insert_subset (Finset.mem_image_of_mem _ ha) (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (cl _ ha))))),rfl⟩

set_option maxHeartbeats 1400000 in
private theorem faces_at_elliptic (F : Refl) (u : Q.G) (ell : ∀ v, grp Q u v = v → v = 0)
    (σ : Finset (AtomOf (CPFVtx Q.B))) :
    σ ∈ orbitC (cpf Q.cs Q.chi) (restrictedAction Q.cs Q.chi u (jColour F)) ∧ σ.Nonempty ↔
      ∃ p : Q.G, ∃ T, AdmU Q F u p T ∧ σ = sheetOrbitFace3 Q F p T := by
  let g := restrictedAction Q.cs Q.chi u (jColour F)
  let f := partner3 Q F
  constructor
  · rintro ⟨hσ,ne⟩
    obtain ⟨atomsσ,cpfσ⟩ := Finset.mem_filter.mp hσ
    obtain ⟨p,T,hT,union⟩ := (cpf_sheet Q _).1 cpfσ
    let v := sheetVertex3 Q p
    have hA {C : AtomOf (CPFVtx Q.B)} (hC : C ∈ σ) : C.val ∈ atoms (cpf Q.cs Q.chi) g := by
      obtain ⟨A,hA,e⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp atomsσ hC)
      exact (congrArg AtomOf.val e) ▸ hA
    have stays {C : AtomOf (CPFVtx Q.B)} (hC : C ∈ σ) {x} (hx : x ∈ C.val) : g x ∈ C.val :=
      (Finset.mem_filter.mp (hA hC)).2.2.1 ▸ Finset.mem_image_of_mem g hx
    have frame {x : CPFVtx Q.B} (hx : x ∈ σ.biUnion AtomOf.val) : x.root ∈ T ∧ x = v x.root := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (union ▸ hx)
      exact ⟨ha,rfl⟩
    have occurs (a) (ha : a ∈ T) : ∃ C ∈ σ, v a ∈ C.val :=
      Finset.mem_biUnion.mp (union ▸ Finset.mem_image_of_mem v ha)
    have next (a) (ha : a ∈ T) : (g (v a)).root ∈ T ∧ g (v a) = v (g (v a)).root := by
      obtain ⟨C,hC,hx⟩ := occurs a ha
      exact frame (Finset.mem_biUnion.mpr ⟨C,hC,stays hC hx⟩)
    have avoid (a) (ha : a ∈ T) : ¬ colourNegative Q.chi.colour (jColour F) a := by
      intro n
      have pt := congrArg CPFVtx.pt (next a ha).2
      change (restrictedAction Q.cs Q.chi u (jColour F) (sheetVertex3 Q p a)).pt =
        grp Q p (lam Q (restrictedAction Q.cs Q.chi u (jColour F) (sheetVertex3 Q p a)).root) at pt
      simp only [restrictedAction,sheetVertex3,if_pos n] at pt
      have zero := congrArg (grp Q p⁻¹) (ell _ pt)
      have lz : lam Q a = 0 := by
        simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply,map_zero] using zero
      have az : a = 0 := weight_inj Q.cs Q.chi (lz.trans (map_zero (wtLinC17 Q.cs Q.chi)).symm)
      obtain ⟨i,_,hi⟩ := n
      exact F16.Glue.simpleRoot_ne_zero i (neg_eq_zero.mp (hi ▸ az))
    have act (a) (ha : a ∈ T) : f a ∈ T ∧ g (v a) = v (f a) := by
      have root : (g (v a)).root = f a := by simp [g,restrictedAction,v,sheetVertex3,avoid a ha,f]
      exact root ▸ next a ha
    have atomEq {C : AtomOf (CPFVtx Q.B)} (hC : C ∈ σ) {a} (ha : a ∈ T) (hx : v a ∈ C.val) :
        ({v a,v (f a)} : Finset _) = C.val := by
      obtain ⟨valid,_,_,mini⟩ := Finset.mem_filter.mp (hA hC)
      have sub := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ((act a ha).2 ▸ stays hC hx))
      apply mini _ ((cpf_isComplex Q.cs Q.chi).2 _ valid _ sub) sub (by simp)
      have back : g (v (f a)) = v a := (act _ (act a ha).1).2.trans (congrArg v (partner3_involutive Q F a))
      change ({v a,v (f a)} : Finset _).image g = _
      simp [(act a ha).2,back,Finset.pair_comm]
    have neT : T.Nonempty := by
      obtain ⟨C,hC⟩ := ne
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (hA hC)).2.1
      exact ⟨x.root,(frame (Finset.mem_biUnion.mpr ⟨C,hC,hx⟩)).1⟩
    have inv : T.image f = T := Finset.Subset.antisymm
      (fun _ hx => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx; exact (act a ha).1)
      (fun a ha => Finset.mem_image.mpr ⟨f a,(act a ha).1,partner3_involutive Q F a⟩)
    refine ⟨p,T,⟨hT,neT,fun i hi ha => avoid _ ha ⟨i,hi,rfl⟩,?_,?_⟩,?_⟩
    · exact (image_decision _ _ _ T).trans inv
    · intro a ha
      have pt := congrArg CPFVtx.pt (act a ha).2
      change (restrictedAction Q.cs Q.chi u (jColour F) (sheetVertex3 Q p a)).pt =
        grp Q p (lam Q (partner3 Q F a)) at pt
      simp only [restrictedAction,sheetVertex3,if_neg (avoid a ha),partner_weight,map_neg,neg_inj] at pt
      have e := congrArg (grp Q p⁻¹) pt
      simpa only [grp,F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply] using e
    · let atom (a : Q.B →₀ ℝ) : AtomOf (CPFVtx Q.B) := ⟨{v a,v (f a)}⟩
      have image : sheetOrbitFace3 Q F p T = T.image atom := by
        ext C; simp [sheetOrbitFace3,sheetOrbitPairs3,atom,v,f]
      rw [image]
      ext C
      constructor
      · intro hC
        obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (hA hC)).2.1
        obtain ⟨ha,ex⟩ := frame (Finset.mem_biUnion.mpr ⟨C,hC,hx⟩)
        exact Finset.mem_image.mpr ⟨x.root,ha,congrArg AtomOf.mk (atomEq hC ha (ex ▸ hx))⟩
      · intro h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨C,hC,hx⟩ := occurs a ha
        exact (show atom a = C from congrArg AtomOf.mk (atomEq hC ha hx)) ▸ hC
  · rintro ⟨p,T,hT,rfl⟩
    exact ⟨face_of_adm Q F u p hT,by simpa [sheetOrbitFace3,sheetOrbitPairs3] using hT.2.1⟩

private theorem parabolic_fix_zero (A : CoxFactor) (L : Finset A.B) {v : A.G} (hn : IsNF A L v 1)
    {H : Type} [Group H] [Finite H] {N : CoxeterMatrix (↥L)}
    (s : CoxeterSystem N H) (ι : H →* A.G)
    (hM : ∀ i j : ↥L, N i j = A.M i.val j.val) (hs : ∀ i : ↥L, ι (s.simple i) = A.cs.simple i.val)
    (w : H) (hw : ι w = v) (x : ↥L →₀ ℝ) (hx : F16.CoxeterSystem.geometricRepresentation s w x = x) : x = 0 := by
  let e := (Subtype.val : ↥L → A.B)
  have hf : pLin A v 1 (Finsupp.mapDomain e x) = Finsupp.mapDomain e x := by
    change HXRF.grp A v (Finsupp.mapDomain id _) = _
    rw [Finsupp.mapDomain_id,←hw,HXRF.grp,F49.BaseApi.transport_apply A.cs s e hM ι hs,hx]
  apply F58.BaseApi.form_eq_zero s
  intro k
  rw [←F49.BaseApi.form_mapDomain e hM]
  have hk := ((hn.2.2 _).1 hf).1 k.val k.property
  change F16.CoxeterSystem.geometricRepresentation A.cs (A.cs.simple (e k)) _ = _ at hk
  rw [F16.Glue.geometricRepresentation_simple_apply,sub_eq_self] at hk
  have hh := (smul_eq_zero.mp hk).resolve_right (F16.Glue.simpleRoot_ne_zero (e k))
  linarith

section FirstBlock

variable (Q : ColouredDiagram) (F : Refl) (u p : Q.G)

noncomputable def orbitAtom (a : Q.B →₀ ℝ) : AtomOf (CPFVtx Q.B) :=
  ⟨({a,partner3 Q F a} : Finset _).image (sheetVertex3 Q p)⟩

private theorem orbitAtom_partner (a : Q.B →₀ ℝ) :
    orbitAtom Q F p (partner3 Q F a) = orbitAtom Q F p a := by
  simp only [orbitAtom,partner3_involutive Q F a,Finset.pair_comm (partner3 Q F a) a]

private theorem orbitAtom_fibre {q : Q.G} {a b : Q.B →₀ ℝ} (he : orbitAtom Q F p a = orbitAtom Q F q b) :
    a = b ∨ a = partner3 Q F b := by
  have e := congrArg (fun A : AtomOf (CPFVtx Q.B) => A.val.image CPFVtx.root) he
  have ab : a ∈ ({b,partner3 Q F b} : Finset _) := by
    have h : ({a,partner3 Q F a} : Finset _) = {b,partner3 Q F b} := by
      simpa [orbitAtom,sheetVertex3,Finset.image_image,Function.comp_def] using e
    rw [←h]
    exact Finset.mem_insert_self _ _
  simpa using ab

private theorem orbitFace_image (T : Finset (Q.B →₀ ℝ)) :
    sheetOrbitFace3 Q F p T = T.image (orbitAtom Q F p) := by
  ext C
  simp [sheetOrbitFace3,sheetOrbitPairs3,orbitAtom]

/-- A fixed partner contributes its lambda vector twice in the two-term orbit sum. -/
noncomputable def orbitMultiplicity (a : Q.B →₀ ℝ) : ℝ :=
  if partner3 Q F a = a then 2 else 1

private theorem mult_pos (a : Q.B →₀ ℝ) : 0 < orbitMultiplicity Q F a := by
  unfold orbitMultiplicity; split <;> norm_num

private theorem mult_partner (a : Q.B →₀ ℝ) :
    orbitMultiplicity Q F (partner3 Q F a) = orbitMultiplicity Q F a := by
  simp only [orbitMultiplicity,partner3_involutive Q F a]
  by_cases h : a = partner3 Q F a
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h)]

noncomputable def cellAtom {T : Finset (Q.B →₀ ℝ)} (a : ↥T) : ↥(sheetOrbitFace3 Q F p T) :=
  ⟨orbitAtom Q F p a.val,orbitFace_image Q F p T ▸ Finset.mem_image_of_mem _ a.property⟩

private theorem cellAtom_onto (T : Finset (Q.B →₀ ℝ)) :
    Function.Surjective (cellAtom Q F p (T := T)) := by
  intro ⟨C,hC⟩
  rw [orbitFace_image] at hC
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
  exact ⟨⟨a,ha⟩,rfl⟩

noncomputable def cellRay (T : Finset (Q.B →₀ ℝ)) :
    ↥(sheetOrbitFace3 Q F p T) → Q.B → ℝ :=
  fibreRay (cellAtom Q F p) (fun a : ↥T => orbitMultiplicity Q F a.val • (lam Q a.val : Q.B → ℝ))

private theorem cellRay_sum (T : Finset (Q.B →₀ ℝ)) (t : ↥(sheetOrbitFace3 Q F p T) → ℝ) :
    ∑ C, t C • cellRay Q F p T C =
      ∑ a : ↥T, (t (cellAtom Q F p a) * orbitMultiplicity Q F a.val) • (lam Q a.val : Q.B → ℝ) := by
  simp only [cellRay,fibreRay_sum,smul_smul]

private theorem coe_sum_lambda (T : Finset (Q.B →₀ ℝ)) (t : (Q.B →₀ ℝ) → ℝ) :
    ⇑(∑ a ∈ T, t a • lam Q a) = ∑ a : ↥T, t a.val • (lam Q a.val : Q.B → ℝ) := by
  ext j
  change _ = (∑ a ∈ T.attach, t a.val • (lam Q a.val : Q.B → ℝ)) j
  rw [Finset.sum_attach T (fun a => t a • (lam Q a : Q.B → ℝ))]
  simp only [Finsupp.finsetSum_apply,Finset.sum_apply,Finsupp.smul_apply,Pi.smul_apply]

private theorem cellRay_independent {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi) :
    LinearIndependent ℝ (cellRay Q F p T) := by
  apply fibreRay_independent _ (cellAtom_onto Q F p T)
  have li : LinearIndependent ℝ (fun a : ↥T => (lam Q a.val : Q.B → ℝ)) :=
    (lambdaIndependent Q.cs Q.chi T hT).map'
      (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap
      (LinearMap.ker_eq_bot.mpr (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).injective)
  apply Fintype.linearIndependent_iff.mpr
  intro t ht a
  simp only [smul_smul] at ht
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ ht a)).resolve_right (mult_pos Q F a.val).ne'

/-- The closed spherical slice of a carrier cone. -/
def closedSlice (T : Finset (Q.B →₀ ℝ)) (y : Q.B → ℝ) : Prop :=
  sph y ∧ (∀ j, ¬ InJ Q F j → y j = 0) ∧
    ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 ≤ t a) ∧ ⇑(∑ a ∈ T, t a • lam Q a) = y

private theorem cone_eq_slice {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (hP : T.image (partner3 Q F) = T) (y : Q.B → ℝ) :
    (sph y ∧ ∃ w : ↥(sheetOrbitFace3 Q F p T) → ℝ, (∀ C, 0 ≤ w C) ∧
      ∑ C, w C • cellRay Q F p T C = y) ↔ closedSlice Q F T y := by
  let f := partner3 Q F
  have closed (a : Q.B →₀ ℝ) (ha : a ∈ T) : f a ∈ T := hP ▸ Finset.mem_image_of_mem _ ha
  constructor
  · rintro ⟨hs,w,hw,he⟩
    let t (a : Q.B →₀ ℝ) := if ha : a ∈ T then w (cellAtom Q F p ⟨a,ha⟩) * orbitMultiplicity Q F a else 0
    have atT (a : ↥T) : t a.val = w (cellAtom Q F p a) * orbitMultiplicity Q F a.val := dif_pos a.property
    have et : ⇑(∑ a ∈ T, t a • lam Q a) = y := by
      rw [coe_sum_lambda,←he,cellRay_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [atT]
    refine ⟨hs,?_,t,fun a ha => (atT ⟨a,ha⟩) ▸ mul_nonneg (hw _) (mult_pos Q F a).le,et⟩
    rw [←et]
    apply (fixedCarrierCoordinates Q F T hT hP t).2
    intro a ha
    have e : cellAtom Q F p (⟨f a,closed a ha⟩ : ↥T) = cellAtom Q F p ⟨a,ha⟩ :=
      Subtype.ext (orbitAtom_partner Q F p a)
    rw [atT ⟨_,closed a ha⟩,atT ⟨a,ha⟩,e,mult_partner]
  · rintro ⟨hs,hJ,t,ht,et⟩
    have inv := (fixedCarrierCoordinates Q F T hT hP t).1 (et ▸ hJ)
    let rep := Function.surjInv (cellAtom_onto Q F p T)
    have hrep (C) : cellAtom Q F p (rep C) = C := Function.surjInv_eq _ C
    let w (C) := t (rep C).val / orbitMultiplicity Q F (rep C).val
    refine ⟨hs,w,fun C => div_nonneg (ht _ (rep C).property) (mult_pos Q F _).le,?_⟩
    rw [cellRay_sum,←et,coe_sum_lambda]
    apply Finset.sum_congr rfl
    intro a _
    let b := rep (cellAtom Q F p a)
    have e : orbitAtom Q F p b.val = orbitAtom Q F p a.val := congrArg Subtype.val (hrep (cellAtom Q F p a))
    have h : t b.val = t a.val ∧ orbitMultiplicity Q F b.val = orbitMultiplicity Q F a.val := by
      rcases orbitAtom_fibre Q F p e with h|h
      · simp [h]
      · exact ⟨h ▸ inv _ a.property,h ▸ mult_partner Q F a.val⟩
    change (t b.val / orbitMultiplicity Q F b.val * orbitMultiplicity Q F a.val) • _ = _
    rw [h.1,h.2,div_mul_cancel₀ _ (mult_pos Q F _).ne']

/-- On every invariant cluster the actual orbit-atom simplex maps homeomorphically
onto the closed spherical slice, including all of its boundary faces. -/
theorem orbitCellHomeomorph {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (hP : T.image (partner3 Q F) = T) :
    ∃ e : stdSimplex ℝ ↥(sheetOrbitFace3 Q F p T) ≃ₜ {y // closedSlice Q F T y},
      ∀ w, (e w).val = radial (∑ C, w.val C • cellRay Q F p T C) := by
  obtain ⟨e,he⟩ := radialSimplex _ (cellRay_independent Q F p hT)
  exact ⟨e.trans ((Homeomorph.refl (Q.B → ℝ)).subtype (q := closedSlice Q F T)
    (fun y => cone_eq_slice Q F p hT hP y)),he⟩

private theorem restrict_adm {T S : Finset (Q.B →₀ ℝ)} (h : AdmU Q F u p T)
    (sub : S ⊆ T) (hne : S.Nonempty) (closed : ∀ a ∈ S, partner3 Q F a ∈ S) :
    AdmU Q F u p S := by
  obtain ⟨ap,com⟩ := (F44.Bridge.mem_gammaC_iff _ _).1 h.1
  refine ⟨(F44.Bridge.mem_gammaC_iff _ _).2 ⟨sub.trans ap,
      fun a ha b hb => com a (sub ha) b (sub hb)⟩,hne,
    fun i hi hs => h.2.2.1 i hi (sub hs),?_,fun a ha => h.2.2.2.2 a (sub ha)⟩
  refine (image_decision _ (inferInstance : DecidableEq (Q.B →₀ ℝ)) (partner3 Q F) S).trans ?_
  ext a
  constructor
  · rintro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact closed _ hb
  · exact fun ha => Finset.mem_image.mpr ⟨_,closed _ ha,partner3_involutive Q F _⟩

private theorem support_of_slice {T : Finset (Q.B →₀ ℝ)} (h : AdmU Q F u p T)
    {y : Q.B → ℝ} (hy : closedSlice Q F T y) :
    ∃ S ⊆ T, AdmU Q F u p S ∧ LamRelU Q S y := by
  obtain ⟨hs,hJ,t,ht,et⟩ := hy
  let S := T.filter (fun a => 0 < t a)
  have sub : S ⊆ T := Finset.filter_subset _ _
  have eq : ∑ a ∈ S, t a • lam Q a = ∑ a ∈ T, t a • lam Q a := by
    apply Finset.sum_subset sub
    intro a ha hn
    have hz : t a = 0 := le_antisymm (le_of_not_gt (fun hp => hn (Finset.mem_filter.mpr ⟨ha,hp⟩))) (ht a ha)
    simp [hz]
  have ne : S.Nonempty := by
    by_contra! he
    have yz : y = 0 := by rw [←et,←eq,he]; simp
    simpa [sph,yz] using hs
  have inv := (fixedCarrierCoordinates Q F _ h.1 (adm_image Q h) t).1 (et ▸ hJ)
  have closed (a) (ha : a ∈ S) : partner3 Q F a ∈ S := by
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨adm_image Q h ▸ Finset.mem_image_of_mem _ ha,inv a ha ▸ hp⟩
  exact ⟨S,sub,restrict_adm Q F u p h sub ne closed,
    t,fun a ha => (Finset.mem_filter.mp ha).2,eq ▸ et⟩

/-- Each frame fibre is covered by the closed slices of its admissible cones. -/
theorem ptU_iff_closedSlice (y : Q.B → ℝ) :
    PtU Q F u p y ↔ ∃ T, AdmU Q F u p T ∧ closedSlice Q F T y := by
  constructor
  · rintro ⟨hs,hJ,T,hT,t,ht,e⟩
    exact ⟨T,hT,hs,hJ,t,fun a ha => (ht a ha).le,e⟩
  · rintro ⟨T,hT,hy⟩
    obtain ⟨S,_,hS,hr⟩ := support_of_slice Q F u p hT hy
    exact ⟨hy.1,hy.2.1,S,hS,hr⟩

end FirstBlock

section Realization

variable {V : Type} [LinearOrder V]

private noncomputable def extendWeights (D : Finset V) : (↥D → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun w v := if hv : v ∈ D then w ⟨v,hv⟩ else 0
  map_add' w z := by ext v; by_cases h : v ∈ D <;> simp [h]
  map_smul' c w := by ext v; by_cases h : v ∈ D <;> simp [h]

private theorem extendWeights_inside (D : Finset V) (w : ↥D → ℝ) (v : ↥D) :
    extendWeights D w v.val = w v := dif_pos v.property

private theorem continuous_extendWeights (D : Finset V) : Continuous (extendWeights D) := by
  apply continuous_pi
  intro v
  by_cases hv : v ∈ D
  · simpa only [extendWeights,LinearMap.coe_mk,AddHom.coe_mk,dif_pos hv] using
      (continuous_apply (⟨v,hv⟩ : ↥D) : Continuous (fun w : ↥D → ℝ => w ⟨v,hv⟩))
  · simpa only [extendWeights,LinearMap.coe_mk,AddHom.coe_mk,dif_neg hv] using
      (continuous_const : Continuous (fun _ : ↥D → ℝ => (0 : ℝ)))

private theorem faceHull_eq (D : Finset V) :
    convexHull ℝ ((fun v : V => Pi.single v (1 : ℝ)) '' (↑D : Set V)) =
      extendWeights D '' stdSimplex ℝ ↥D := by
  rw [←convexHull_rangle_single_eq_stdSimplex,(extendWeights D).image_convexHull]
  congr 1
  have eq (a : ↥D) : extendWeights D (Pi.single a 1) = Pi.single a.val 1 := by
    ext v
    by_cases hv : v ∈ D
    · by_cases e : a.val = v
      · subst v; simp [extendWeights,hv]
      · have hh : a ≠ ⟨v,hv⟩ := fun h => e (congrArg Subtype.val h)
        simp [extendWeights,hv,Pi.single_apply,hh,Ne.symm hh,e,Ne.symm e]
    · have e : a.val ≠ v := fun h => hv (h ▸ a.property)
      simp [extendWeights,hv,Pi.single_apply,e,e.symm]
  ext y
  exact ⟨fun ⟨v,hv,hy⟩ => ⟨_,⟨⟨v,hv⟩,rfl⟩,(eq _).trans hy⟩,
    fun ⟨_,⟨v,rfl⟩,hy⟩ => ⟨v.val,v.property,(eq _).symm.trans hy⟩⟩

private theorem homeo_of_quotient_kernels {A X Y : Type} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] {f : A → X} {g : A → Y}
    (hf : Topology.IsQuotientMap f) (hg : Topology.IsQuotientMap g)
    (ker : ∀ a b, f a = f b ↔ g a = g b) : Nonempty (X ≃ₜ Y) := by
  have eq : Setoid.ker f = Setoid.ker g := Setoid.ext ker
  let e := Topology.IsQuotientMap.homeomorph (f := (⟨f,hf.continuous⟩ : C(A,X))) hf
  have h : Nonempty (Quotient (Setoid.ker f) ≃ₜ Y) := by
    rw [eq]
    exact ⟨Topology.IsQuotientMap.homeomorph (f := (⟨g,hg.continuous⟩ : C(A,Y))) hg⟩
  exact ⟨e.symm.trans h.some⟩

end Realization

section ChartComparison

variable (Q : ColouredDiagram) (F : Refl) (u p : Q.G)

private abbrev Bary (Q : ColouredDiagram) := AtomOf (CPFVtx Q.B) → ℝ

private noncomputable def raw (S : Finset (Q.B →₀ ℝ)) (x : Bary Q) : Q.B → ℝ :=
  ⇑(∑ a ∈ S, (x (orbitAtom Q F p a) * orbitMultiplicity Q F a) • lam Q a)

private structure Presentation (x : Bary Q) (y : Q.B → ℝ) (S : Finset (Q.B →₀ ℝ)) : Prop where
  adm : AdmU Q F u p S
  nonneg : ∀ C, 0 ≤ x C
  active : ∀ C, C ∈ sheetOrbitFace3 Q F p S ↔ 0 < x C
  total : ∑ C ∈ sheetOrbitFace3 Q F p S, x C = 1
  sphere : sph y
  direction : y = radial (raw Q F p S x)

private theorem raw_scaled (S : Finset (Q.B →₀ ℝ)) (x : Bary Q) (k : ℝ) :
    ⇑(∑ a ∈ S, (k * (x (orbitAtom Q F p a) * orbitMultiplicity Q F a)) • lam Q a) =
      k • raw Q F p S x := by
  simp only [raw,mul_smul,← Finset.smul_sum,Finsupp.coe_smul]

private theorem presentation_coord {x : Bary Q} {y : Q.B → ℝ} {S : Finset (Q.B →₀ ℝ)}
    (h : Presentation Q F u p x y S) :
    ∃ k : ℝ, 0 < k ∧ (∀ a ∈ S, 0 < k * (x (orbitAtom Q F p a) * orbitMultiplicity Q F a)) ∧
      ⇑(∑ a ∈ S, (k * (x (orbitAtom Q F p a) * orbitMultiplicity Q F a)) • lam Q a) = y := by
  have nz : raw Q F p S x ≠ 0 := by
    intro hz
    have he := h.direction
    rw [hz,radial,smul_zero] at he
    simpa [sph,he] using h.sphere
  refine ⟨_,inv_pos.mpr (radius_pos nz),?_,(raw_scaled Q F p S x _).trans h.direction.symm⟩
  intro a ha
  exact mul_pos (inv_pos.mpr (radius_pos nz)) (mul_pos ((h.active _).1
    (orbitFace_image Q F p S ▸ Finset.mem_image_of_mem _ ha)) (mult_pos Q F a))

private theorem chart_presentation {T : Finset (Q.B →₀ ℝ)} (hT : AdmU Q F u p T)
    (w : stdSimplex ℝ ↥(sheetOrbitFace3 Q F p T)) :
    let x := extendWeights (sheetOrbitFace3 Q F p T) w.val
    let y := radial (∑ C, w.val C • cellRay Q F p T C)
    ∃ S, Presentation Q F u p x y S := by
  intro x y
  let σ := sheetOrbitFace3 Q F p T
  let A := orbitAtom Q F p
  let S := T.filter fun a => 0 < x (A a)
  have sub : S ⊆ T := Finset.filter_subset _ _
  have nx (C) : 0 ≤ x C := by
    by_cases hc : C ∈ σ
    · change 0 ≤ extendWeights σ w.val C
      rw [extendWeights_inside σ w.val ⟨C,hc⟩]
      exact w.property.1 _
    · change 0 ≤ (if h : C ∈ σ then w.val ⟨C,h⟩ else 0)
      simp [hc]
  have active (C) : C ∈ sheetOrbitFace3 Q F p S ↔ 0 < x C := by
    rw [orbitFace_image]
    constructor
    · intro hc
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp ha).2
    · intro hc
      have mem : C ∈ σ := by
        by_contra hn
        change 0 < (if h : C ∈ σ then w.val ⟨C,h⟩ else 0) at hc
        simp [hn] at hc
      rw [show σ = T.image A from orbitFace_image Q F p T] at mem
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hc⟩,rfl⟩
  have ss : sheetOrbitFace3 Q F p S ⊆ σ := by
    rw [orbitFace_image,show σ = T.image A from orbitFace_image Q F p T]
    exact Finset.image_subset_image sub
  have tot : ∑ C ∈ sheetOrbitFace3 Q F p S, x C = 1 := by
    rw [Finset.sum_subset ss (fun C _ hn => le_antisymm (le_of_not_gt (fun hp => hn ((active C).2 hp))) (nx C))]
    rw [←Finset.sum_attach σ x]
    exact (Finset.sum_congr rfl (fun C _ => extendWeights_inside σ w.val C)).trans w.property.2
  have ne : S.Nonempty := by
    by_contra! he
    simp [he,sheetOrbitFace3,sheetOrbitPairs3] at tot
  have hs : AdmU Q F u p S := by
    apply restrict_adm Q F u p hT sub ne
    intro a ha
    have h := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨adm_image Q hT ▸ Finset.mem_image_of_mem _ h.1,
      by simpa only [A,orbitAtom_partner] using h.2⟩
  have et : raw Q F p T x = ∑ C, w.val C • cellRay Q F p T C := by
    rw [raw,coe_sum_lambda,cellRay_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [←extendWeights_inside σ w.val (cellAtom Q F p a)]; rfl
  have small : raw Q F p S x = raw Q F p T x := by
    unfold raw
    congr 1
    apply Finset.sum_subset sub
    intro a ha hn
    have hz : x (A a) = 0 := le_antisymm (le_of_not_gt (fun hp => hn (Finset.mem_filter.mpr ⟨ha,hp⟩))) (nx _)
    simp [show x (orbitAtom Q F p a) = 0 from hz]
  obtain ⟨e,he⟩ := orbitCellHomeomorph Q F p hT.1 (adm_image Q hT)
  exact ⟨S,hs,nx,active,tot,by change sph (radial _); rw [←he w]; exact (e w).property.1,
    congrArg radial (small.trans et).symm⟩

end ChartComparison

section Identifications

variable {Q : ColouredDiagram} {F : Refl} {u p q : Q.G} {S D : Finset (Q.B →₀ ℝ)}

private theorem atom_comparison {a b : Q.B →₀ ℝ} (e : orbitAtom Q F p a = orbitAtom Q F q b) :
    (a = b ∨ a = partner3 Q F b) ∧ orbitAtom Q F p a = orbitAtom Q F q a := by
  have labels := orbitAtom_fibre Q F p e
  refine ⟨labels,?_⟩
  rcases labels with rfl | rfl
  · exact e
  · exact e.trans (orbitAtom_partner Q F q b).symm

private theorem recover_labels (hD : AdmU Q F u q D)
    (e : sheetOrbitFace3 Q F p S ⊆ sheetOrbitFace3 Q F q D) :
    ∀ a ∈ S, a ∈ D ∧ orbitAtom Q F p a = orbitAtom Q F q a := by
  intro a ha
  rw [orbitFace_image,orbitFace_image] at e
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (e (Finset.mem_image_of_mem _ ha))
  obtain ⟨labels,agree⟩ := atom_comparison he.symm
  refine ⟨?_,agree⟩
  rcases labels with rfl|rfl
  · exact hb
  · exact adm_image Q hD ▸ Finset.mem_image_of_mem _ hb

private theorem compare_presentations {x z : Bary Q} {y v : Q.B → ℝ}
    (h : Presentation Q F u p x y S) (k : Presentation Q F u q z v D) :
    x = z ↔ y = v ∧ S = D ∧ sheetOrbitFace3 Q F p S = sheetOrbitFace3 Q F q D := by
  constructor
  · rintro rfl
    have faces : sheetOrbitFace3 Q F p S = sheetOrbitFace3 Q F q D :=
      Finset.ext fun C => (h.active C).trans (k.active C).symm
    have fwd := recover_labels k.adm faces.subset
    have back := recover_labels h.adm faces.symm.subset
    have eq : S = D := Finset.Subset.antisymm (fun a ha => (fwd a ha).1) (fun a ha => (back a ha).1)
    refine ⟨?_,eq,faces⟩
    subst D
    rw [h.direction,k.direction]
    apply congrArg radial
    unfold raw
    apply congrArg DFunLike.coe
    exact Finset.sum_congr rfl fun a ha => by rw [(fwd a ha).2]
  · rintro ⟨rfl,rfl,faces⟩
    obtain ⟨b,hb,_,eb⟩ := presentation_coord Q F u p h
    obtain ⟨c,hc,_,ec⟩ := presentation_coord Q F u q k
    have coeff := lambdaCoordinates_unique Q.cs Q.chi h.adm.1 _ _ (DFunLike.coe_injective (eb.trans ec.symm))
    have active (C) (hC : C ∈ sheetOrbitFace3 Q F p S) : b*x C = c*z C := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (orbitFace_image Q F p S ▸ hC)
      have ee := coeff a ha
      rw [←(recover_labels k.adm faces.subset a ha).2] at ee
      exact mul_right_cancel₀ (mult_pos Q F a).ne' (by simpa only [mul_assoc] using ee)
    have sum := Finset.sum_congr rfl active
    rw [←Finset.mul_sum,←Finset.mul_sum,h.total,faces,k.total,mul_one,mul_one] at sum
    subst c
    funext C
    by_cases hC : C ∈ sheetOrbitFace3 Q F p S
    · exact mul_left_cancel₀ hb.ne' (active C hC)
    · have zero1 := le_antisymm (le_of_not_gt (fun hp => hC ((h.active C).2 hp))) (h.nonneg C)
      have zero2 := le_antisymm (le_of_not_gt (fun hp => hC (faces ▸ (k.active C).2 hp))) (k.nonneg C)
      exact zero1.trans zero2.symm

theorem sheetOverlap (Q : ColouredDiagram) (p q : Q.G) (T : Finset (Q.B →₀ ℝ)) :
    T.image (sheetVertex3 Q p) = T.image (sheetVertex3 Q q) ↔
      ∀ a ∈ T, grp Q (p⁻¹*q) (lam Q a) = lam Q a := by
  classical
  constructor
  · intro h a ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem (sheetVertex3 Q p) ha)
    have root : b = a := congrArg CPFVtx.root he
    subst b
    have pt := congrArg CPFVtx.pt he
    change grp Q q (lam Q a) = grp Q p (lam Q a) at pt
    rw [grp,F16.Glue.geometricRepresentation_mul_apply]
    exact (congrArg (grp Q p⁻¹) pt).trans (F16.Glue.geometricRepresentation_inv_apply_apply Q.cs p _)
  · intro h
    apply Finset.image_congr
    intro a ha
    apply F58.ProjApi.cpfvtx_eq (show (sheetVertex3 Q p a).root = (sheetVertex3 Q q a).root from rfl)
    change grp Q p (lam Q a) = grp Q q (lam Q a)
    calc
      _ = grp Q p (grp Q (p⁻¹*q) (lam Q a)) := congrArg (grp Q p) (h a ha).symm
      _ = _ := by rw [grp,←F16.Glue.geometricRepresentation_mul_apply,mul_inv_cancel_left]

/-- Equality of the actual partner-orbit faces in two sheets is exactly
pointwise stabilization of their lambda weights. -/
theorem orbitFaceOverlap (Q : ColouredDiagram) (F : Refl) (p q : Q.G) (T : Finset (Q.B →₀ ℝ))
    (closed : ∀ a ∈ T, partner3 Q F a ∈ T) :
    sheetOrbitFace3 Q F p T = sheetOrbitFace3 Q F q T ↔
      ∀ a ∈ T, grp Q (p⁻¹*q) (lam Q a) = lam Q a := by
  classical
  let f := partner3 Q F
  let atom (s : Q.G) (a : Q.B →₀ ℝ) := AtomOf.mk (({a,f a} : Finset _).image (sheetVertex3 Q s))
  have spec (s) : sheetOrbitFace3 Q F s T = T.image (atom s) := by
    ext c
    simp [sheetOrbitFace3,sheetOrbitPairs3,atom,f]
  have union (s) : (sheetOrbitFace3 Q F s T).biUnion AtomOf.val = T.image (sheetVertex3 Q s) := by
    rw [spec]
    ext x
    constructor
    · intro h
      obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hb with rfl | h
      · exact Finset.mem_image_of_mem _ ha
      · exact Finset.mem_image_of_mem _ ((Finset.mem_singleton.mp h).symm ▸ closed a ha)
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (atom s) ha,
        Finset.mem_image_of_mem _ (Finset.mem_insert_self a {f a})⟩
  constructor
  · intro eq
    apply (sheetOverlap Q p q T).1
    rw [←union p,←union q,eq]
  · intro fix
    have point (a) (ha : a ∈ T) : sheetVertex3 Q p a = sheetVertex3 Q q a := by
      have singles := (sheetOverlap Q p q {a}).2 (fun b hb => (Finset.mem_singleton.mp hb).symm ▸ fix a ha)
      simpa only [Finset.image_singleton,Finset.singleton_inj] using singles
    rw [spec,spec]
    apply Finset.image_congr
    intro a ha
    apply congrArg AtomOf.mk
    apply Finset.image_congr
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact point _ ha
    · exact point b ((Finset.mem_singleton.mp h).symm ▸ closed a ha)

private abbrev ModelPoints (Q : ColouredDiagram) (F : Refl) (u : Q.G) {P : Type} (fr : P → Q.G) :=
  Σ p : P, {y : Q.B → ℝ // PtU Q F u (fr p) y}

private def FrameRel (Q : ColouredDiagram) (F : Refl) (u : Q.G) {P : Type} (fr : P → Q.G)
    (x z : ModelPoints Q F u fr) : Prop :=
  x.2.val = z.2.val ∧ ∃ T ∈ gammaC Q.chi, LamRelU Q T x.2.val ∧
    ∀ a ∈ T, grp Q ((fr x.1)⁻¹ * fr z.1) (lam Q a) = lam Q a

theorem frameRel_iff (Q : ColouredDiagram) (F : Refl) (u : Q.G) {P : Type} (fr : P → Q.G)
    (x z : ModelPoints Q F u fr)
    {T : Finset (Q.B →₀ ℝ)} (hT : AdmU Q F u (fr x.1) T) (hy : LamRelU Q T x.2.val) :
    FrameRel Q F u fr x z ↔ x.2.val = z.2.val ∧
      sheetOrbitFace3 Q F (fr x.1) T = sheetOrbitFace3 Q F (fr z.1) T := by
  have closed (a) (ha : a ∈ T) : partner3 Q F a ∈ T :=
    adm_image Q hT ▸ Finset.mem_image_of_mem (partner3 Q F) ha
  rw [orbitFaceOverlap Q F _ _ T closed]
  constructor
  · rintro ⟨eq,D,hD,hd,hfix⟩
    have e := lamRelK_carrier_unique Q.cs Q.chi hD hT.1 hd hy
    exact ⟨eq,e ▸ hfix⟩
  · rintro ⟨eq,hfix⟩
    exact ⟨eq,T,hT.1,hy,hfix⟩

private noncomputable def modelKey {P : Type} {fr : P → Q.G} (z : ModelPoints Q F u fr) :=
  (z.2.val, sheetOrbitFace3 Q F (fr z.1) z.2.property.2.2.choose)

private theorem rel_iff_key {P : Type} {fr : P → Q.G} (z w : ModelPoints Q F u fr) :
    FrameRel Q F u fr z w ↔ modelKey z = modelKey w := by
  obtain ⟨az,hz⟩ := z.2.property.2.2.choose_spec
  obtain ⟨aw,hw⟩ := w.2.property.2.2.choose_spec
  rw [frameRel_iff Q F u fr z w az hz,modelKey,modelKey,Prod.mk.injEq]
  exact and_congr_right fun ey => by
    have eq := lamRelK_carrier_unique Q.cs Q.chi az.1 aw.1 (ey ▸ hz) hw
    rw [eq]

/-- The quotient generates no additional identifications beyond its carrier stabilizers. -/
theorem quot_eq_iff {P : Type} {fr : P → Q.G} (z w : ModelPoints Q F u fr) :
    Quot.mk (FrameRel Q F u fr) z = Quot.mk _ w ↔ FrameRel Q F u fr z w := by
  constructor
  · intro eq
    let f := Quot.lift (modelKey (Q := Q) (F := F) (u := u) (fr := fr))
      (fun z w h => (rel_iff_key z w).1 h)
    exact (rel_iff_key z w).2 (congrArg f eq)
  · exact Quot.sound

end Identifications

section Assembly

variable (Q : ColouredDiagram) (F : Refl) (u : Q.G) {P : Type} [Finite P] (fr : P → Q.G)

private abbrev Charts := {i : P × ↥(gammaC Q.chi) //
  AdmU Q F u (fr i.1) i.2.val}

private noncomputable abbrev ChartFace (i : Charts Q F u fr) := sheetOrbitFace3 Q F (fr i.val.1) i.val.2.val
private abbrev ChartSpace := Σ i : Charts Q F u fr, stdSimplex ℝ ↥(ChartFace Q F u fr i)

private noncomputable def chartHome (i : Charts Q F u fr) :=
  (orbitCellHomeomorph Q F (fr i.val.1) i.property.1 (adm_image Q i.property)).choose

private noncomputable def chartPoint (d : ChartSpace Q F u fr) : ModelPoints Q F u fr :=
  let y := chartHome Q F u fr d.1 d.2
  ⟨d.1.val.1,⟨y.val,(ptU_iff_closedSlice Q F u _ y.val).2 ⟨_,d.1.property,y.property⟩⟩⟩

private noncomputable def chartBary (d : ChartSpace Q F u fr) : Bary Q :=
  extendWeights (ChartFace Q F u fr d.1) d.2.val

private theorem chartPoint_quotient : Topology.IsQuotientMap (chartPoint Q F u fr) := by
  have hc : Continuous (chartPoint Q F u fr) := by
    apply continuous_sigma
    intro i
    let g (w : stdSimplex ℝ ↥(ChartFace Q F u fr i)) : {y // PtU Q F u (fr i.val.1) y} :=
      (chartPoint Q F u fr ⟨i,w⟩).2
    have cg : Continuous g := by
      apply (continuous_induced_rng (f := (Subtype.val : {y // PtU Q F u (fr i.val.1) y} → (Q.B → ℝ)))).mpr
      change Continuous (fun w => ((chartHome Q F u fr i) w).val)
      exact continuous_subtype_val.comp (f := fun w => chartHome Q F u fr i w) (chartHome Q F u fr i).continuous
    have inc : Continuous (Sigma.mk (β := fun p : P => {y // PtU Q F u (fr p) y}) i.val.1) := continuous_sigmaMk
    exact inc.comp cg
  apply hc.isClosedMap.isQuotientMap hc
  rintro ⟨p,y⟩
  obtain ⟨T,hT,hy⟩ := (ptU_iff_closedSlice Q F u (fr p) y.val).1 y.property
  let i : Charts Q F u fr := ⟨(p,⟨T,hT.1⟩),hT⟩
  let z : {v // closedSlice Q F T v} := ⟨y.val,hy⟩
  refine ⟨⟨i,(chartHome Q F u fr i).symm z⟩,?_⟩
  apply congrArg (Sigma.mk p)
  apply Subtype.ext
  change ((chartHome Q F u fr i) ((chartHome Q F u fr i).symm z)).val = z.val
  rw [Homeomorph.apply_symm_apply]

private theorem chartBary_kernel (d e : ChartSpace Q F u fr) :
    chartBary Q F u fr d = chartBary Q F u fr e ↔
      Quot.mk (FrameRel Q F u fr) (chartPoint Q F u fr d) = Quot.mk _ (chartPoint Q F u fr e) := by
  have pres (s : ChartSpace Q F u fr) : ∃ S, Presentation Q F u (fr s.1.val.1)
      (chartBary Q F u fr s) (chartPoint Q F u fr s).2.val S := by
    have h := (orbitCellHomeomorph Q F (fr s.1.val.1) s.1.property.1 (adm_image Q s.1.property)).choose_spec s.2
    change (chartPoint Q F u fr s).2.val = _ at h
    rw [h]
    exact chart_presentation Q F u _ s.1.property s.2
  obtain ⟨S,hs⟩ := pres d
  obtain ⟨D,hd⟩ := pres e
  obtain ⟨k,_,hk,ek⟩ := presentation_coord Q F u _ hs
  obtain ⟨c,_,hc,ec⟩ := presentation_coord Q F u _ hd
  have rs : LamRelU Q S (chartPoint Q F u fr d).2.val := ⟨_,hk,ek⟩
  have rd : LamRelU Q D (chartPoint Q F u fr e).2.val := ⟨_,hc,ec⟩
  rw [compare_presentations hs hd,quot_eq_iff,frameRel_iff Q F u fr _ _ hs.adm rs]
  apply and_congr_right
  intro ey
  have eq := lamRelK_carrier_unique Q.cs Q.chi hs.adm.1 hd.adm.1 (ey ▸ rs) rd
  subst D
  simp only [eq_self,true_and] <;> rfl

/-- Geometric assembly for a finite family of frames whose admissible orbit faces cover the complex. -/
private theorem assemble (X : Finset (Finset (AtomOf (CPFVtx Q.B))))
    (faces : ∀ σ, σ ∈ X ∧ σ.Nonempty ↔ ∃ i : P, ∃ T, AdmU Q F u (fr i) T ∧
      σ = sheetOrbitFace3 Q F (fr i) T) :
    Nonempty (LSTOPK.realize X ≃ₜ Quot (FrameRel Q F u fr)) := by
  have cover (x : Bary Q) : x ∈ LSTOPK.realize X ↔ ∃ d, chartBary Q F u fr d = x := by
    simp only [LSTOPK.realize,Set.mem_iUnion]
    constructor
    · rintro ⟨σ,hσ,hx⟩
      obtain ⟨w,hw,ew⟩ := faceHull_eq σ ▸ hx
      have ne : σ.Nonempty := by
        by_contra! he
        subst σ
        have := hw.2
        simp at this
      obtain ⟨p,T,hT,rfl⟩ := (faces σ).1 ⟨hσ,ne⟩
      exact ⟨⟨⟨(p,⟨T,hT.1⟩),hT⟩,⟨w,hw⟩⟩,ew⟩
    · rintro ⟨⟨i,w⟩,rfl⟩
      have hσ := ((faces (ChartFace Q F u fr i)).2
        ⟨i.val.1,i.val.2.val,i.property,rfl⟩).1
      refine ⟨_,hσ,?_⟩
      rw [faceHull_eq]
      exact ⟨w.val,w.property,rfl⟩
  let f (d : ChartSpace Q F u fr) : LSTOPK.realize X := ⟨chartBary Q F u fr d,(cover _).2 ⟨d,rfl⟩⟩
  have cf : Continuous f := continuous_sigma fun i =>
    ((continuous_extendWeights (ChartFace Q F u fr i)).comp continuous_subtype_val).subtype_mk _
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨d,hd⟩ := (cover _).1 x.property
    exact ⟨d,Subtype.ext hd⟩
  exact homeo_of_quotient_kernels (cf.isClosedMap.isQuotientMap cf sf)
    (isQuotientMap_quot_mk.comp (chartPoint_quotient Q F u fr))
    (fun d e => Subtype.ext_iff.trans (chartBary_kernel Q F u fr d e))

end Assembly

end Geometry

private noncomputable def factorDiagram (Q : CoxFactor) : Geometry.ColouredDiagram where
  B := Q.B
  M := Q.M
  G := Q.G
  cs := Q.cs
  chi := Q.chi

theorem modelU : MODEL_U := by
  intro Q F u L b _ _ hb core _
  let R := factorDiagram Q
  let P := ↥(parabolic Q.cs (↑L))
  have adm (p : Q.G) (T : Finset (Q.B →₀ ℝ)) : AdmU Q F u p T ↔ Geometry.AdmU R F u p T := by
    constructor <;> rintro ⟨ht,ne,hn,inv,fix⟩ <;>
      exact ⟨ht,ne,hn,(image_decision _ _ _ T).trans inv,fix⟩
  have pe : (fun (p : P) y => PtU Q F u p.val y) = fun (p : P) y => Geometry.PtU R F u p.val y := by
    funext p y
    apply propext
    constructor <;> rintro ⟨hs,hj,T,hT,hy⟩
    · exact ⟨hs,hj,T,(adm _ _).1 hT,hy⟩
    · exact ⟨hs,hj,T,(adm _ _).2 hT,hy⟩
  let target (points : P → (Q.B → ℝ) → Prop) :=
    Nonempty (LSTOPK.realize (Ublk Q F u 1 L b) ≃ₜ Quot
      (fun (x z : Σ p : P, {y // points p y}) => x.2.val = z.2.val ∧
        ∃ T ∈ gammaC Q.chi, LamRelU Q T x.2.val ∧ ∀ a ∈ T, grp Q (x.1.val⁻¹*z.1.val) (lam Q a) = lam Q a))
  change target (fun p y => PtU Q F u p.val y)
  rw [pe]
  apply Geometry.assemble R F u (Subtype.val : P → Q.G) (Ublk Q F u 1 L b)
  intro σ
  apply (nonemptyFace_iff_admU Q F u L b hb core σ).trans
  exact exists_congr fun p => exists_congr fun T => and_congr (adm p.val T) Iff.rfl

/-- The frame quotient for the fixed-point-free parabolic member. -/
theorem modelK : MODEL_K := by
  intro Q F u L hn _ _ H _ _ N s χ ι hM _ hs _ _ v hv
  let R : Geometry.ColouredDiagram := { B := ↥L, M := N, G := H, cs := s, chi := χ }
  exact Geometry.assemble R F v id (orbitC (cpf s χ) (restrictedAction s χ v (jColour F)))
    (Geometry.faces_at_elliptic R F v (Geometry.parabolic_fix_zero Q L hn s ι hM hs v hv))

end HXLD7MAux

theorem LSLD7M.unitProof_LD7MODEL : LSLD7M.UNIT_LD7MODEL := by
  exact ⟨HXLD7MAux.modelU,HXLD7MAux.modelK⟩

namespace LSLD7H

open F1 F16 F18 HXT486 HXRF HXRF.U22tAux

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

def COMPARE : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G),
    IsNF Q L u 1 → Mixed Q u 1 → IsBlockMin Q L b 1 → IsCoreBlock Q F u 1 L b 1 →
      (∀ j, InJ Q F j → j ∈ L) → ∀ {H : Type} [Group H] [Finite H] {N : CoxeterMatrix (↥L)}
        (s : CoxeterSystem N H) (χ : Bicolouring s) (ι : H →* Q.G),
        (∀ i j : ↥L, N i j = Q.M i.val j.val) → (∀ i : ↥L, χ.colour i = Q.chi.colour i.val) →
        (∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val) → Function.Injective ι →
        ι.range = parabolic Q.cs (↑L) → ∀ v : H, ι v = u →
          Nonempty (LSTOPK.realize (Ublk Q F u 1 L b) ≃ₜ
            LSTOPK.realize (orbitC (cpf s χ) (restrictedAction s χ v (jColour F))))

def UNIT_LD7HOMEO : Prop :=
  LSLD7M.MODEL_U → LSLD7M.MODEL_K → CambrianChamberFan4 → LSCAMBK.SHARDCONTR → LSCAMBK.SHARDONE → COMPARE

end LSLD7H

namespace HXLD7HAux

open F1 F16 F18 HXT486 HXRF HXRF.U22tAux HXLD7Aux LSLD7M LSCAMBK

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Weights

variable {B G : Type} [Fintype B] [Group G] [Finite G] {N : CoxeterMatrix B}
  (s : CoxeterSystem N G) (χ : Bicolouring s)

private theorem weight_injective : Function.Injective (wtLinC17 s χ) := by
  intro x y eq
  ext i
  have h := congrArg (F16.CoxeterMatrix.geometricForm N (simpleRoot i)) eq
  change F16.CoxeterMatrix.geometricForm N (simpleRoot i) (wtC17 s χ x) =
    F16.CoxeterMatrix.geometricForm N (simpleRoot i) (wtC17 s χ y) at h
  rw [chamber_simple_pair_c17,chamber_simple_pair_c17] at h
  cases e : χ.colour i <;> simp [e] at h <;> exact h

private theorem weights_rel (D : Finset (B →₀ ℝ)) (x : B →₀ ℝ) :
    LamRelK s χ D (wtLinC17 s χ x) ↔ RootRelint3 D x := by
  constructor
  · rintro ⟨t,ht,eq⟩
    refine ⟨t,ht,weight_injective s χ ?_⟩
    rw [map_sum]
    simp only [map_smul]
    exact DFunLike.ext' eq
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t,ht,?_⟩
    rw [map_sum]
    simp only [map_smul]
    rfl

private theorem weights_unique {T D : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ)
    (hD : D ∈ gammaC χ) {y : B → ℝ} (h : LamRelK s χ T y) (k : LamRelK s χ D y) : T = D := by
  obtain ⟨t,ht,et⟩ := h
  obtain ⟨d,hd,ed⟩ := k
  apply basis3Unique s χ hT hD t d ht hd rfl
  apply weight_injective s χ
  simp only [map_sum,map_smul]
  exact DFunLike.ext' (ed.trans et.symm)

end Weights

theorem averagedCarrier (Q : CoxFactor) (F : Refl) (T : Finset (Q.B →₀ ℝ))
    (hT : T ∈ gammaC Q.chi) (closed : T.image (partner3 Q F) = T) (y : Q.B → ℝ) :
    ((LamRelU Q T y ∧ ∀ i, ¬ InJ Q F i → y i = 0) ↔
      ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) ∧
        ⇑(∑ a ∈ T, t a • ((1/2 : ℝ) • (lam Q a + lam Q (partner3 Q F a)))) = y) ∧
    (LamRelU Q T y → ∀ E ∈ gammaC Q.chi, LamRelU Q E y → E = T) := by
  classical
  let f := partner3 Q F
  have inv (a) : f (f a) = a := partner3_involutive Q F a
  have perm : T.image f = T := (image_decision _ _ _ T).trans closed
  have mem {a} (ha : a ∈ T) : f a ∈ T := perm ▸ Finset.mem_image_of_mem f ha
  have symmSum (t : (Q.B →₀ ℝ) → ℝ) :
      (∑ a ∈ T, t a • ((1/2 : ℝ) • (lam Q a + lam Q (f a)))) =
      ∑ a ∈ T, ((t a + t (f a))/2) • lam Q a := by
    have reindex : (∑ a ∈ T, t a • lam Q (f a)) = ∑ a ∈ T, t (f a) • lam Q a := by
      calc
        _ = ∑ a ∈ T.image f, t (f a) • lam Q a := by
          rw [Finset.sum_image (partner3_involutive Q F).injective.injOn]
          exact Finset.sum_congr rfl fun a _ => by
            change t a • lam Q (f a) = t (f (f a)) • lam Q (f a)
            rw [inv]
        _ = _ := by rw [perm]
    calc
      _ = (1/2 : ℝ) • ((∑ a ∈ T, t a • lam Q a) + ∑ a ∈ T, t a • lam Q (f a)) := by
        rw [← Finset.sum_add_distrib,Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← smul_add,smul_comm]
      _ = _ := by
        rw [reindex,← Finset.sum_add_distrib,Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← add_smul,smul_smul]; congr 1; ring
  refine ⟨?_,fun h E hE he => weights_unique Q.cs Q.chi hE hT he h⟩
  constructor
  · rintro ⟨h,hs⟩
    obtain ⟨t,ht,e⟩ := h
    have same := (fixedCarrierCoordinates Q F T hT closed t).1
      (fun i hi => (congrFun e i).trans (hs i hi))
    refine ⟨t,ht,?_⟩
    rw [symmSum]
    convert e using 2
    exact Finset.sum_congr rfl fun a ha => by rw [show t (f a) = t a from same a ha]; ring_nf
  · rintro ⟨t,ht,e⟩
    rw [symmSum] at e
    let w (a) := (t a + t (f a))/2
    have same (a) (_ : a ∈ T) : w (f a) = w a := by simp [w,inv,add_comm]
    refine ⟨⟨w,fun a ha => by exact div_pos (add_pos (ht a ha) (ht _ (mem ha))) (by norm_num),e⟩,?_⟩
    intro i hi
    exact (congrFun e i).symm.trans ((fixedCarrierCoordinates Q F T hT closed w).2 same i hi)

section LocalChambers

variable (Q : CoxFactor)

private theorem largeShift (x d : Q.B →₀ ℝ) :
    ∃ n : ℝ, 0 < n ∧ ∀ r ∈ roots Q.cs, rayPair5 Q r x ≠ 0 →
      |rayPair5 Q r d| < n * |rayPair5 Q r x| := by
  classical
  letI := Fintype.ofFinite Q.G
  obtain ⟨n,hn,shift⟩ := shiftC17 (fun k : Q.G × Q.B => -|chamberPair5 Q k.1 k.2 x|)
    (fun k => |chamberPair5 Q k.1 k.2 d|)
  refine ⟨n,hn,?_⟩
  rintro _ ⟨w,i,rfl⟩ hx
  by_contra! h
  have eq := shift (w,i) (show 0 ≤ n * -|chamberPair5 Q w i x| + |chamberPair5 Q w i d| by
    change |chamberPair5 Q w i d| ≥ n * |chamberPair5 Q w i x| at h
    linarith)
  exact hx (abs_nonpos_iff.mp (neg_nonneg.mp eq))

private theorem shiftPositive {n a b : ℝ} (h : |b| < n * |a|) (ha : 0 < a) :
    0 < n*a+b := by rw [abs_of_pos ha] at h; linarith [neg_abs_le b]

private theorem shiftNegative {n a b : ℝ} (h : |b| < n * |a|) (ha : a < 0) :
    n*a+b < 0 := by rw [abs_of_neg ha] at h; linarith [le_abs_self b]

/-- The bottom and top chambers incident to a point, specified by their inversion sets. -/
private theorem orientedChamber (x : Q.B →₀ ℝ) (top : Bool) :
    ∃ w : Q.G, rootChamber4 Q.cs Q.chi w x ∧ ∀ r ∈ positiveRoots Q.cs,
      (negRoot4 Q.cs w r ↔ rayPair5 Q r x < 0 ∨ (rayPair5 Q r x = 0 ∧ top = true)) := by
  classical
  obtain ⟨a,ha,regular⟩ := interiorSigns5 Q 1
  have pos (r) (hr : r ∈ positiveRoots Q.cs) : 0 < rayPair5 Q r a := by
    apply lt_of_le_of_ne _ (regular r hr).symm
    apply (pairSign5 Q 1 hr ha).2
    change ¬ ¬ F8.IsNonneg (grp Q (1:Q.G)⁻¹ r)
    rw [not_not,inv_one,grp,F16.Glue.geometricRepresentation_one_apply]
    exact hr.2
  let d := if top then -a else a
  obtain ⟨n,_,bound⟩ := largeShift Q x d
  obtain ⟨w,hw⟩ := chamber_cover_c17 Q.cs Q.chi (n • x + d)
  have oriented (r) (hr : r ∈ roots Q.cs) (hz : rayPair5 Q r x < 0) :
      rayPair5 Q r (n • x + d) < 0 := by
    rw [map_add,map_smul,smul_eq_mul]
    exact shiftNegative (bound r hr hz.ne) hz
  refine ⟨w,fun i => le_of_not_gt (fun h => (hw i).not_gt (oriented _ ⟨w,i,rfl⟩ h)),?_⟩
  intro r hr
  have sign := pairSign5 Q w hr hw
  rcases lt_trichotomy (rayPair5 Q r x) 0 with neg|zero|positive
  · exact iff_of_true (not_not.mp fun h => (sign.2 h).not_gt (oriented r hr.1 neg)) (Or.inl neg)
  · have ed : rayPair5 Q r (n • x+d) = rayPair5 Q r d := by rw [map_add,map_smul,smul_eq_mul,zero,mul_zero,zero_add]
    cases ht : top
    · have pos' : 0 < rayPair5 Q r (n • x+d) := ed ▸ (by simpa [d,ht] using pos r hr)
      simp [zero,ht,show ¬ negRoot4 Q.cs w r from fun h => pos'.not_ge (sign.1 h)]
    · have neg' : rayPair5 Q r (n • x+d) < 0 := ed ▸ (by simpa [d,ht] using neg_neg_of_pos (pos r hr))
      simp [zero,ht,show negRoot4 Q.cs w r from not_not.mp fun h => neg'.not_ge (sign.2 h)]
  · have pos' : 0 < rayPair5 Q r (n • x+d) := by
      rw [map_add,map_smul,smul_eq_mul]
      exact shiftPositive (bound r hr.1 positive.ne') positive
    exact iff_of_false (fun h => pos'.not_ge (sign.1 h))
      (fun h => h.elim positive.not_gt (fun he => positive.ne' he.1))

private theorem pairInChamberBasis (w : Q.G) (r x : Q.B →₀ ℝ) :
    rayPair5 Q r x = ∑ j : Q.B, grp Q w⁻¹ r j * chamberPair5 Q w j x := by
  let v := grp Q w⁻¹ r
  have he : grp Q w v = r := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w r
  change form4 Q r (lam Q x) = _
  conv_lhs => rw [←he,←simple_decomp4 v,map_sum,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; rfl

private theorem simplePositiveAtBottom (x : Q.B →₀ ℝ) (w : Q.G)
    (bot : ∀ r ∈ positiveRoots Q.cs, negRoot4 Q.cs w r ↔ rayPair5 Q r x < 0)
    (i : Q.B) (hz : chamberPair5 Q w i x = 0) :
    grp Q w (simpleRoot i) ∈ positiveRoots Q.cs := by
  let b := grp Q w (simpleRoot i)
  have root : b ∈ roots Q.cs := ⟨w,i,rfl⟩
  refine ⟨root,?_⟩
  by_contra h
  have neg := (F8.root_nonneg_or_nonpos Q.cs b root).1.resolve_left h
  have pos : -b ∈ positiveRoots Q.cs := ⟨(F8.neg_mem_roots_iff Q.cs b).2 root,fun j => neg_nonneg.mpr (neg j)⟩
  have invert : negRoot4 Q.cs w (-b) := by
    intro hp
    have hh := hp i
    change 0 ≤ grp Q w⁻¹ (- (grp Q w (simpleRoot i))) i at hh
    rw [map_neg,show grp Q w⁻¹ (grp Q w (simpleRoot i)) = simpleRoot i from
      F16.Glue.geometricRepresentation_inv_apply_apply Q.cs w _] at hh
    norm_num [simpleRoot] at hh
  have bad := (bot _ pos).1 invert
  change form4 Q (-b) (lam Q x) < 0 at bad
  rw [map_neg,LinearMap.neg_apply,show form4 Q b (lam Q x) = 0 from hz,neg_zero] at bad
  exact lt_irrefl _ bad

private theorem oppositeInOneCone (T C : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (hC : C ∈ gammaC Q.chi) (x d : Q.B →₀ ℝ) (rel : RootRelint3 T x)
    (n : ℝ) (hn : 0 < n) (plus : nnRootCone3 C (n • x + d)) (minus : nnRootCone3 C (n • x - d))
    (l : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) (ann : ∀ a ∈ T, l a = 0) : l d = 0 := by
  classical
  obtain ⟨S,hS,spos⟩ := nonnegativeCarrier Q.cs Q.chi hC plus
  obtain ⟨R,hR,rpos⟩ := nonnegativeCarrier Q.cs Q.chi hC minus
  have union : S ∪ R ∈ gammaC Q.chi := gamma_sub4
    (Finset.union_subset (support_subset_of_cone3 Q hC hS spos plus) (support_subset_of_cone3 Q hC hR rpos minus)) hC
  obtain ⟨b,hb,eb⟩ := boundary3_add spos rpos
  obtain ⟨a,ha,ea⟩ := rel
  have eq : S ∪ R = T := by
    apply basis3Unique Q.cs Q.chi union hT b (fun z => (n+n)*a z) hb (fun z hz => mul_pos (add_pos hn hn) (ha z hz)) eb
    calc
      _ = (n+n) • (∑ z ∈ T, a z • z) := by rw [Finset.smul_sum]; simp only [mul_smul]
      _ = _ := by rw [ea,add_smul]; abel
  have vanish {E : Finset (Q.B →₀ ℝ)} {z : Q.B →₀ ℝ} (hE : E ⊆ T)
      (h : RootRelint3 E z) : l z = 0 := by
    obtain ⟨t,_,ht⟩ := h
    rw [←ht,map_sum]
    exact Finset.sum_eq_zero fun a ha => by simp [map_smul,ann a (hE ha)]
  have h1 := vanish (eq ▸ Finset.subset_union_left (s₁ := S) (s₂ := R)) spos
  have h0 := vanish (Finset.Subset.refl T) (show RootRelint3 T x from ⟨a,ha,ea⟩)
  simpa [map_add,map_smul,h0] using h1

/-- A wall of the bottom incident chamber whose normal annihilates the carrier
is uncontracted. The join with the opposite facet chamber detects contraction. -/
theorem carrierWallUncontracted (fan : CambrianChamberFan4)
    (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) (x : Q.B →₀ ℝ) (rel : RootRelint3 T x)
    (w : Q.G) (hw : rootChamber4 Q.cs Q.chi w x)
    (bot : ∀ r ∈ positiveRoots Q.cs, negRoot4 Q.cs w r ↔ rayPair5 Q r x < 0)
    (i : Q.B) (ann : ∀ a ∈ T, chamberPair5 Q w i a = 0) :
    ¬ cambrianRel4 Q.cs Q.chi w (w*Q.cs.simple i) := by
  classical
  let d := chamberRay5 Q w i
  let u := w * Q.cs.simple i
  have zero : chamberPair5 Q w i x = 0 := by
    obtain ⟨t,_,eq⟩ := rel
    rw [←eq,map_sum]
    exact Finset.sum_eq_zero fun a ha => by simp [map_smul,ann a ha]
  have hu : rootChamber4 Q.cs Q.chi u x := by
    intro j
    change 0 ≤ chamberPair5 Q (w*Q.cs.simple i) j x
    rw [chamberPairSimple5,zero,mul_zero,sub_zero]
    exact hw j
  obtain ⟨n,hn,bound⟩ := largeShift Q x d
  let xp := n • x + d
  let xm := n • x - d
  obtain ⟨m,hm,M⟩ := orientedChamber Q xp true
  obtain ⟨z,hz,Z⟩ := orientedChamber Q xm true
  have pplus (r) : rayPair5 Q r xp = n*rayPair5 Q r x + rayPair5 Q r d := by simp [xp]
  have pminus (r) : rayPair5 Q r xm = n*rayPair5 Q r x - rayPair5 Q r d := by simp [xm]
  have mInv (r) (hr : r ∈ positiveRoots Q.cs) : negRoot4 Q.cs m r ↔ rayPair5 Q r xp ≤ 0 := by
    rw [M r hr]; simp only [and_true]; exact ⟨fun v => v.elim le_of_lt Eq.le,fun v => v.lt_or_eq⟩
  have zInv (r) (hr : r ∈ positiveRoots Q.cs) : negRoot4 Q.cs z r ↔ rayPair5 Q r x ≤ 0 := by
    have zle : negRoot4 Q.cs z r ↔ rayPair5 Q r xm ≤ 0 := by
      rw [Z r hr]; simp only [and_true]; exact ⟨fun v => v.elim le_of_lt Eq.le,fun v => v.lt_or_eq⟩
    rw [zle,pminus]
    rcases lt_trichotomy (rayPair5 Q r x) 0 with h|h|h
    · have b := bound r hr.1 h.ne
      rw [abs_of_neg h] at b
      exact iff_of_true (by linarith [neg_abs_le (rayPair5 Q r d)]) h.le
    · have nn := (pairSign5 Q w hr (chamberRayMem5 Q w i)).2 (fun hi => ((bot r hr).1 hi).ne h)
      exact iff_of_true (by rw [h,mul_zero,zero_sub]; exact neg_nonpos.mpr nn) h.le
    · have b := bound r hr.1 h.ne'
      rw [abs_of_pos h] at b
      exact iff_of_false (by linarith [le_abs_self (rayPair5 Q r d)]) h.not_ge
  have wm : weakLe4 Q.cs w m := by
    intro r hr hh
    have h := (bot r hr).1 hh
    exact (mInv r hr).2 ((pplus r) ▸ (shiftNegative (bound r hr.1 h.ne) h).le)
  have uz : weakLe4 Q.cs u z := fun r hr hi => (zInv r hr).2 ((pairSign5 Q u hr hu).1 hi)
  have mz : weakLe4 Q.cs m z := by
    intro r hr hi
    apply (zInv r hr).2
    by_contra! h
    have hneg := (mInv r hr).1 hi
    rw [pplus] at hneg
    exact (shiftPositive (bound r hr.1 h.ne') h).not_ge hneg
  have join : isLub4 (weakLe4 Q.cs) u m z := by
    refine ⟨uz,mz,?_⟩
    intro k uk mk r hr hrz
    rcases ((zInv r hr).1 hrz).lt_or_eq with h|h
    · exact mk r hr (wm r hr ((bot r hr).2 h))
    · let v := grp Q w⁻¹ r
      have hv : F8.IsNonneg v := not_not.mp (fun hn => ((bot r hr).1 hn).ne h)
      have vanish (j : Q.B) (hj : v j ≠ 0) : chamberPair5 Q w j x = 0 := by
        have sum := pairInChamberBasis Q w r x
        have le := Finset.single_le_sum (s := Finset.univ) (f := fun j => v j * chamberPair5 Q w j x)
          (fun j _ => mul_nonneg (hv j) (hw j)) (Finset.mem_univ j)
        exact (mul_eq_zero.mp (le_antisymm (le.trans (sum.symm.trans h).le) (mul_nonneg (hv j) (hw j)))).resolve_left hj
      have invj (j : Q.B) (hj : v j ≠ 0) : negRoot4 Q.cs k (grp Q w (simpleRoot j)) := by
        have eq := vanish j hj
        have pos := simplePositiveAtBottom Q x w bot j eq
        by_cases he : j = i
        · subst j
          apply uk _ pos
          intro nn
          have hh := nn i
          have back : grp Q u⁻¹ (grp Q w (simpleRoot i)) = -simpleRoot i := by
            change grp Q (w*Q.cs.simple i)⁻¹ _ = _
            have opp : grp Q (w*Q.cs.simple i) (simpleRoot i) = -grp Q w (simpleRoot i) :=
              F16.Glue.geometricRepresentation_mul_simple_simpleRoot Q.cs w i
            rw [←neg_eq_iff_eq_neg.mpr opp,map_neg]
            exact congrArg Neg.neg (vec_inv Q _ _)
          change 0 ≤ grp Q u⁻¹ (grp Q w (simpleRoot i)) i at hh
          rw [back] at hh
          norm_num [simpleRoot] at hh
        · apply mk _ pos
          apply (mInv _ pos).2
          rw [pplus]
          change n * chamberPair5 Q w j x + chamberPair5 Q w j (chamberRay5 Q w i) ≤ 0
          rw [eq,chamberRayPair5,if_neg he]
          simp
      obtain ⟨q,hq,regular⟩ := interiorSigns5 Q k
      have neg : rayPair5 Q r q ≤ 0 := by
        rw [pairInChamberBasis Q w r q]
        apply Finset.sum_nonpos
        intro j _
        by_cases hj : v j = 0
        · change v j * _ ≤ 0
          simp [hj]
        · exact mul_nonpos_of_nonneg_of_nonpos (hv j) ((pairSign5 Q k
            (simplePositiveAtBottom Q x w bot j (vanish j hj)) hq).1 (invj j hj))
      by_contra hk
      exact regular r hr (le_antisymm neg ((pairSign5 Q k hr hq).2 hk))
  intro contracted
  have eq := cambrianRel4.join contracted (cambrianRel4.refl m)
    (show isLub4 (weakLe4 Q.cs) w m m from ⟨wm,fun _ _ h => h,fun _ _ h => h⟩) join
  obtain ⟨C,hC,cm,cz⟩ := (chamber_cone_rel_of_fan4 Q.cs Q.chi _ ⟨.refl,.symm,.trans⟩
    (fan Q.B Q.G Q.M Q.cs Q.chi) m z).2 eq
  have bad := oppositeInOneCone Q T C hT hC x d rel n hn (cm xp hm) (cz xm hz) (chamberPair5 Q w i) ann
  rw [show chamberPair5 Q w i d = 1 by rw [show d = chamberRay5 Q w i from rfl,chamberRayPair5,if_pos rfl]] at bad
  exact one_ne_zero bad

private theorem genericCarrier (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ x, RootRelint3 T x ∧ ∀ r ∈ positiveRoots Q.cs, rayPair5 Q r x = 0 →
      ∀ a ∈ T, rayPair5 Q r a = 0 := by
  classical
  letI : Fintype ↥(positiveRoots Q.cs) := (F26.Glue.positiveRoots_finite Q.cs).fintype
  obtain ⟨time,ht⟩ := rayTime5 Q
  have aps := ((F44.Bridge.mem_gammaC_iff _ _).1 hT).1
  obtain ⟨x,rel,sig⟩ := lexPositive5 (fun r : ↥(positiveRoots Q.cs) => rayPair5 Q r.val)
    (fun a => (time a : ℤ)) T (fun r a ha b hb h k => by exact_mod_cast ht _ r.property a (aps ha) b (aps hb) h k)
  refine ⟨x,rel,?_⟩
  intro r hr hz a ha
  have nonpos (b) (hb : b ∈ T) : rayPair5 Q r b ≤ 0 :=
    le_of_not_gt (fun pos => hz.not_gt ((sig ⟨r,hr⟩).2 ⟨b,hb,pos⟩))
  obtain ⟨t,hpos,eq⟩ := rel
  have sum : ∑ b ∈ T, t b * rayPair5 Q r b = 0 := by
    rw [←eq,map_sum] at hz
    simpa only [map_smul,smul_eq_mul] using hz
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos (fun b hb =>
    mul_nonpos_of_nonneg_of_nonpos (hpos b hb).le (nonpos b hb))).1 sum a ha)).resolve_left (hpos a ha).ne'

private theorem movePair (w : Q.G) (j : Q.B) (z : Q.B →₀ ℝ) :
    form4 Q (simpleRoot j) (grp Q w⁻¹ z) = form4 Q (grp Q w (simpleRoot j)) z := by
  have eq := F16.Glue.geometricForm_geometricRepresentation Q.cs w (simpleRoot j) (grp Q w⁻¹ z)
  rw [show F16.CoxeterSystem.geometricRepresentation Q.cs w (grp Q w⁻¹ z) = z from
    F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w z] at eq
  exact eq.symm

/-- Conjugated standard parabolic generators suffice for every element fixing the selected point. -/
private theorem fixesFromWalls (w g : Q.G) (z b : Q.B →₀ ℝ) (ch : z ∈ chamber Q.cs w)
    (fixed : grp Q g z = z) (walls : ∀ j, form4 Q (grp Q w (simpleRoot j)) z = 0 →
      form4 Q (grp Q w (simpleRoot j)) b = 0) : grp Q g b = b := by
  let z' := grp Q w⁻¹ z
  let b' := grp Q w⁻¹ b
  have bz : grp Q w z' = z := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w z
  have bb : grp Q w b' = b := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w b
  have ch' : z' ∈ F8.closedChamber Q.M := fun i => (movePair Q w i z).symm ▸ ch i
  have k := (F8.fix_iff_mem_parabolic Q.cs ch' (w⁻¹*g*w)).1
    ((fixed_conj Q g w z').2 (by rw [show vec Q w z' = z from bz]; exact fixed))
  have sub : F8.parabolic Q.cs (F8.wallIndices Q.M z') ≤ F8.CH.fixSubgroup Q.cs b' := by
    rw [F8.parabolic,Subgroup.closure_le]
    rintro _ ⟨j,hj,rfl⟩
    exact F8.CH.simple_apply_of_form_eq_zero Q.cs ((movePair Q w j b).trans (walls j ((movePair Q w j z).symm.trans hj)))
  have h := (fixed_conj Q g w b').1 (sub k)
  change grp Q g (grp Q w b') = grp Q w b' at h
  rwa [bb] at h

end LocalChambers

section Chart
variable (Q : CoxFactor) (L : Finset Q.B) {H : Type} [Group H] [Finite H]
  {N : CoxeterMatrix (↥L)} (s : CoxeterSystem N H) (χ : Bicolouring s)
  (ι : H →* Q.G) (hM : ∀ i j : ↥L, N i j = Q.M i.val j.val)
  (hs : ∀ i : ↥L, ι (s.simple i) = Q.cs.simple i.val)
  (hc : ∀ i : ↥L, χ.colour i = Q.chi.colour i.val)
  (hrange : ι.range = parabolic Q.cs (↑L))

local notation "emb" => Finsupp.lmapDomain ℝ ℝ (Subtype.val : L → Q.B)
local notation "A" => F16.CoxeterMatrix.geometricForm Q.M
local notation "P" => F16.CoxeterMatrix.geometricForm N

include hM hc in
private theorem restrictedSum (T : Finset (Q.B →₀ ℝ)) (t : (Q.B →₀ ℝ) → ℝ)
    (Y : Q.B →₀ ℝ) (eq : ∑ a ∈ T, t a • lam Q a = Y) (supp : ∀ i ∉ L, Y i = 0) :
    wtLinC17 s χ (∑ a ∈ T, t a • a.subtypeDomain (· ∈ L)) = Y.subtypeDomain (· ∈ L) := by
  let z := Y.subtypeDomain (· ∈ L)
  have lift : emb z = Y := by
    ext i
    by_cases hi : i ∈ L
    · let j : ↥L := ⟨i,hi⟩
      change Finsupp.mapDomain Subtype.val z (Subtype.val j) = _
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      rfl
    · change Finsupp.mapDomain Subtype.val z i = _
      rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j,e⟩ => hi (e ▸ j.property)),supp i hi]
  obtain ⟨π,hπ,_⟩ := parabolicProjection Q L s χ
  have proj : π (emb z) = z := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero s
    intro i
    rw [map_sub,sub_eq_zero,hπ]
    change A (Finsupp.mapDomain Subtype.val (simpleRoot i)) (Finsupp.mapDomain Subtype.val z) = _
    rw [F49.ProdApiAuxBlock.mapDomain_simpleRoot,F49.BaseApi.form_mapDomain _ hM]
  rw [lift,← eq,map_sum] at proj
  rw [map_sum]
  simp only [map_smul,projectWeight Q L s χ hc π hπ] at proj
  simp only [map_smul]
  exact proj

include hM hs hc hrange in

theorem restrictedCarrier (fan : CambrianChamberFan4) (F : Refl)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi)
    (hne : T.Nonempty) (hB : ∀ i, InJ Q F i → -simpleRoot i ∉ T)
    (hclosed : T.image (partner3 Q F) = T) :
    ∃ D ∈ gammaC χ, D.Nonempty ∧ (∀ i, χ.colour i = jColour F → -simpleRoot i ∉ D) ∧
      D.image (fun a => F16.CoxeterSystem.geometricRepresentation s (χ.prod (!(jColour F))) a) = D ∧
      (∀ y : Q.B → ℝ, LamRelU Q T y → (∀ i ∉ L, y i = 0) →
        ∀ E ∈ gammaC χ, LamRelK s χ E (fun j : ↥L => y j.val) ↔ E = D) ∧
      ∀ g : H, (∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation s g (LamK s χ b) = LamK s χ b) →
        ∀ a ∈ T, grp Q (ι g) (lam Q a) = lam Q a := by
  classical
  obtain ⟨_,nz,_,D,hD,avoid,rot,_,car⟩ :=
    firstBlockCarrier Q L s χ ι hM hs hc hrange fan F hJL T hT hne hB hclosed
  let x := ∑ a ∈ T, a.subtypeDomain (· ∈ L)
  have atSum : RootRelint3 D x := by simpa only [x,one_smul] using car (fun _ => 1) (by simp)
  have nonempty : D.Nonempty := by
    by_contra! h
    obtain ⟨t,_,sum⟩ := atSum
    have zero : x = 0 := by simpa [h] using sum.symm
    exact nz (show wtLinC17 s χ x = 0 by rw [zero,map_zero])
  have rot' : D.image (fun a => F16.CoxeterSystem.geometricRepresentation s (χ.prod (!(jColour F))) a) = D := by
    calc
      _ = D.image (fun a => (Fx χ F ⟨a,0⟩).root) := Finset.image_congr (fun a ha =>
        (halfOnB s χ F (((F44.Bridge.mem_gammaC_iff _ _).1 hD).1 ha)
          (fun i hi e => avoid i hi (e ▸ ha))).symm)
      _ = D := (image_decision _ _ _ D).trans rot
  refine ⟨D,hD,nonempty,avoid,rot',?_,?_⟩
  · rintro y ⟨t,ht,eq⟩ supp
    let Y := ∑ a ∈ T, t a • lam Q a
    have hsupp (i) (hi : i ∉ L) : Y i = 0 := (congrFun eq i).trans (supp i hi)
    have rest := restrictedSum Q L s χ hM hc T t Y rfl hsupp
    have mem := (weights_rel s χ D _).2 (car t ht)
    rw [rest] at mem
    have ycoord : ⇑(Y.subtypeDomain (· ∈ L)) = fun i : ↥L => y i.val := funext (fun i => congrFun eq i.val)
    rw [ycoord] at mem
    exact fun E hE => ⟨fun he => weights_unique s χ hE hD he mem,fun he => he ▸ mem⟩
  · obtain ⟨E,hE,ecar,le⟩ := carrierStabilizerLe Q L s χ ι hM hs hc hrange fan T hT
    have eSum : RootRelint3 E x := by simpa only [x,one_smul] using ecar (fun _ => 1) (by simp)
    have eq := weights_unique s χ hE hD ((weights_rel s χ E x).2 eSum) ((weights_rel s χ D x).2 atSum)
    subst E
    exact le

include hs hc in
private theorem map_colour (F : Refl) (hJL : ∀ i, InJ Q F i → i ∈ L) :
    ι (χ.prod (jColour F)) = Q.chi.prod (jColour F) := by
  classical
  let c := jColour F
  let I := Finset.univ.filter (fun i : ↥L => χ.colour i = c)
  let J := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = c)
  let e : ↥L ↪ Q.B := Function.Embedding.subtype _
  have eq : I.map e = J := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc j).symm.trans (Finset.mem_filter.mp hj).2⟩
    · intro h
      let j : ↥L := ⟨i,hJL i (Finset.mem_filter.mp h).2⟩
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc j).trans (Finset.mem_filter.mp h).2⟩,rfl⟩
  refine (Finset.map_noncommProd _ _ _ ι).trans ?_
  refine (Finset.noncommProd_congr rfl (fun j _ => hs j) _).trans ?_
  have comm : ((I.map e : Finset Q.B) : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) := by
    rw [eq]
    exact fun i hi j hj _ => Q.chi.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  refine Eq.trans (b := (I.map e).noncommProd Q.cs.simple comm) ?_ (Finset.noncommProd_congr eq (fun _ _ => rfl) _)
  simp only [Finset.noncommProd,Finset.map_val,Multiset.map_map]
  rfl

private theorem sph_restrict (y : Q.B → ℝ) (support : ∀ i ∉ L, y i = 0) :
    sph (fun i : ↥L => y i.val) ↔ sph y := by
  unfold sph
  change (∑ j ∈ L.attach, y j.val ^ 2) = 1 ↔ _
  rw [Finset.sum_attach L (fun i => y i ^ 2)]
  rw [Finset.sum_subset (Finset.subset_univ L) (fun i _ hi => by simp [support i hi])]

include hM hs hc hrange in

theorem liftModelPoint (fan : CambrianChamberFan4) (F : Refl)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (v p : H) (y : Q.B → ℝ) (out : ∀ i ∉ L, y i = 0)
    (point : PtK s χ (jColour F) v p (fun i : ↥L => y i.val)) :
    PtU Q F (ι v) (ι p) y := by
  classical
  obtain ⟨sphere,support,D,adm,rel⟩ := point
  obtain ⟨hD,_,avoid,_,face⟩ := adm
  obtain ⟨r,hr,es⟩ := rel
  let x := ∑ a ∈ D, r a • a
  have hx : RootRelint3 D x := ⟨r,hr,rfl⟩
  have ex : ⇑(wtLinC17 s χ x) = fun j : ↥L => y j.val := by
    dsimp only [x]
    rw [map_sum]
    simp only [map_smul]
    exact es
  let c := jColour F
  let g := χ.prod c * (p⁻¹*v*p)
  have hg : ι g = Q.chi.prod c * ((ι p)⁻¹ * ι v * ι p) := by
    simp only [g,c,map_mul,map_inv,map_colour Q L s χ ι hs hc F hJL]
  have fixed (a) (ha : a ∈ D) :
      F16.CoxeterSystem.geometricRepresentation s g (LamK s χ a) = LamK s χ a := by
    rw [show g = χ.prod c * (p⁻¹*v*p) from rfl,F16.Glue.geometricRepresentation_mul_apply,face a ha,
      ← F16.Glue.geometricRepresentation_mul_apply,F44.Bridge.prod_mul_self,F16.Glue.geometricRepresentation_one_apply]
  obtain ⟨d,ed,rest,T,hT,rt,avoidT,cl,_⟩ := liftParabolicCarrier Q L s χ ι hM hs hc hrange fan F
    (ι v) (ι p) (hrange ▸ (show ι p ∈ ι.range from ⟨p,rfl⟩)) hJL g hg D x hD hx avoid
    (fun j hj => (congrFun ex j).trans (support j hj)) fixed
  have ey : ⇑(lam Q d) = y := by
    rw [ed]
    funext i
    by_cases hi : i ∈ L
    · let j : ↥L := ⟨i,hi⟩
      change Finsupp.mapDomain Subtype.val _ (Subtype.val j) = _
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact congrFun ex j
    · change Finsupp.mapDomain Subtype.val _ i = _
      rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j,e⟩ => hi (e ▸ j.property)),out i hi]
  have lrel : LamRelU Q T y := ey ▸ (weights_rel Q.cs Q.chi T d).2 rt
  have hne : T.Nonempty := by
    by_contra! he
    obtain ⟨t,_,ht⟩ := lrel
    have zero (i : Q.B) : y i = 0 := by simpa [he] using (congrFun ht i).symm
    have bad : (0 : ℝ) = 1 := by simpa [sph,zero] using sphere
    norm_num at bad
  have closed : T.image (partner3 Q F) = T := by
    ext a
    exact ⟨fun h => by obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h; exact cl b hb,
      fun h => Finset.mem_image.mpr ⟨_,cl a h,partner3_involutive Q F a⟩⟩
  have suppY (i) (hi : ¬ InJ Q F i) : y i = 0 := by
    by_cases hl : i ∈ L
    · let j : ↥L := ⟨i,hl⟩
      exact support j (fun h => hi ((hc j).symm.trans h))
    · exact out i hl
  obtain ⟨E,hE,_,_,_,car,le⟩ := restrictedCarrier Q L s χ ι hM hs hc hrange fan F hJL T hT hne avoidT closed
  have eq := (car y lrel out D hD).1 ((congrArg (fun z => LamRelK s χ D z) ex) ▸ (weights_rel s χ D x).2 hx)
  subst E
  refine ⟨(sph_restrict Q L y out).1 sphere,suppY,T,⟨hT,hne,avoidT,closed,?_⟩,lrel⟩
  intro a ha
  have f := le g fixed a ha
  rw [hg] at f
  have z := congrArg (grp Q (Q.chi.prod c)) f
  change vec Q _ (vec Q _ _) = _ at z
  rw [←vec_mul,←mul_assoc,F44.Bridge.prod_mul_self,one_mul] at z
  exact z

/-- The ambient-to-parabolic stabilizer inclusion at a supported model point. -/
def StabilizerDescent (F : Refl) (u : Q.G) : Prop :=
  ∀ (p : H) (T : Finset (Q.B →₀ ℝ)) (D : Finset (↥L →₀ ℝ)) (y : Q.B → ℝ),
    PtU Q F u (ι p) y → AdmU Q F u (ι p) T → LamRelU Q T y →
    D ∈ gammaC χ → LamRelK s χ D (fun i : ↥L => y i.val) →
    ∀ g : H, (∀ a ∈ T, grp Q (ι g) (lam Q a) = lam Q a) →
      ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation s g (LamK s χ b) = LamK s χ b

include hM hs hc hrange in
private theorem restrictModelPoint (fan : CambrianChamberFan4) (F : Refl)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (v : H)
    (descent : StabilizerDescent Q L s χ ι F (ι v)) (p : H) (y : Q.B → ℝ)
    (point : PtU Q F (ι v) (ι p) y) : PtK s χ (jColour F) v p (fun j : ↥L => y j.val) := by
  obtain ⟨sphere,supp,T,adm,rel⟩ := point
  have out (i) (hi : i ∉ L) := supp i (fun h => hi (hJL i h))
  obtain ⟨hT,hn,avoid,inv,fixed⟩ := adm
  obtain ⟨D,hD,hnD,avoidD,invD,car,_⟩ := restrictedCarrier Q L s χ ι hM hs hc hrange fan F hJL T hT hn avoid inv
  have relD := (car y rel out D hD).2 rfl
  refine ⟨(sph_restrict Q L y out).2 sphere,fun j hj => supp j.val (fun h => hj ((hc j).trans h)),
    D,⟨hD,hnD,avoidD,(image_decision _ _ _ D).trans invD,?_⟩,relD⟩
  let c := jColour F
  let g := χ.prod c * (p⁻¹*v*p)
  have hg : ι g = Q.chi.prod c * ((ι p)⁻¹ * ι v * ι p) := by
    simp only [g,c,map_mul,map_inv,map_colour Q L s χ ι hs hc F hJL]
  have f (a) (ha : a ∈ T) : grp Q (ι g) (lam Q a) = lam Q a := by
    rw [hg]
    change vec Q (_ * _) _ = _
    rw [vec_mul,show vec Q ((ι p)⁻¹ * ι v * ι p) (lam Q a) = vec Q (Q.chi.prod c) (lam Q a) from fixed a ha,
      ←vec_mul,F44.Bridge.prod_mul_self]
    exact F16.Glue.geometricRepresentation_one_apply _ _
  have h := descent p T D y ⟨sphere,supp,T,⟨hT,hn,avoid,inv,fixed⟩,rel⟩ ⟨hT,hn,avoid,inv,fixed⟩ rel hD relD g f
  intro b hb
  have z := congrArg (F16.CoxeterSystem.geometricRepresentation s (χ.prod c)) (h b hb)
  change F16.CoxeterSystem.geometricRepresentation s (χ.prod c)
    (F16.CoxeterSystem.geometricRepresentation s (χ.prod c * (p⁻¹*v*p)) _) = _ at z
  rw [← F16.Glue.geometricRepresentation_mul_apply,←mul_assoc,F44.Bridge.prod_mul_self,one_mul] at z
  exact z

include hM hs hc hrange in
private theorem relation_iff (fan : CambrianChamberFan4) (F : Refl)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (v : H) (descent : StabilizerDescent Q L s χ ι F (ι v))
    (p q : H) (y : Q.B → ℝ) (point : PtU Q F (ι v) (ι p) y) :
    (∃ T ∈ gammaC Q.chi, LamRelU Q T y ∧ ∀ a ∈ T, grp Q ((ι p)⁻¹ * ι q) (lam Q a) = lam Q a) ↔
    ∃ D ∈ gammaC χ, LamRelK s χ D (fun i : ↥L => y i.val) ∧
      ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation s (p⁻¹*q) (LamK s χ b) = LamK s χ b := by
  obtain ⟨T,adm,rel⟩ := point.2.2
  obtain ⟨hT,hn,avoid,inv,fixed⟩ := adm
  have out (i) (hi : i ∉ L) := point.2.1 i (fun h => hi (hJL i h))
  obtain ⟨D,hD,_,_,_,car,le⟩ := restrictedCarrier Q L s χ ι hM hs hc hrange fan F hJL T hT hn avoid inv
  have hd := (car y rel out D hD).2 rfl
  constructor
  · rintro ⟨E,hE,re,f⟩
    have eq := weights_unique Q.cs Q.chi hE hT re rel
    subst E
    exact ⟨D,hD,hd,descent p T D y point ⟨hT,hn,avoid,inv,fixed⟩ rel hD hd (p⁻¹*q)
      (by simpa only [map_mul,map_inv] using f)⟩
  · rintro ⟨E,hE,re,f⟩
    have eq := (car y rel out E hE).1 re
    subst E
    exact ⟨T,hT,rel,by simpa only [map_mul,map_inv] using le (p⁻¹*q) f⟩

private def extendCoord (y : ↥L → ℝ) (i : Q.B) : ℝ :=
  if hi : i ∈ L then y ⟨i,hi⟩ else 0

include hM hs hc hrange in
/-- The coordinate maps descend to the two model quotients as soon as the reverse stabilizer inclusion holds. -/
theorem modelQuotientOfDescent (fan : CambrianChamberFan4) (F : Refl)
    (hJL : ∀ i, InJ Q F i → i ∈ L) (hinj : Function.Injective ι) (v : H)
    (descent : StabilizerDescent Q L s χ ι F (ι v)) :
    Nonempty (Quot (RelU Q F (ι v) L) ≃ₜ Quot (RelK s χ (jColour F) v)) := by
  classical
  let Wpar := parabolic Q.cs (↑L)
  have into (p : H) : ι p ∈ Wpar := by change ι p ∈ parabolic Q.cs (↑L); rw [←hrange]; exact ⟨p,rfl⟩
  let e : H ≃ ↥Wpar := Equiv.ofBijective (fun p => (⟨ι p,into p⟩ : ↥Wpar))
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),fun p => by
      obtain ⟨q,hq⟩ := (show p.val ∈ ι.range from hrange.symm ▸ p.property)
      exact ⟨q,Subtype.ext hq⟩⟩
  let Z := Σ p : ↥Wpar, {y : Q.B → ℝ // PtU Q F (ι v) p.val y}
  let K := Σ p : H, {y : ↥L → ℝ // PtK s χ (jColour F) v p y}
  have einv (p : ↥Wpar) : ι (e.symm p) = p.val := congrArg Subtype.val (e.apply_symm_apply p)
  have rest (z : ↥L → ℝ) : (fun j : ↥L => extendCoord Q L z j.val) = z := by
    funext j
    simp [extendCoord,j.property]
  have extrest (z : Q.B → ℝ) (sup : ∀ i ∉ L, z i = 0) :
      extendCoord Q L (fun j : ↥L => z j.val) = z := by
    funext i
    by_cases hi : i ∈ L <;> simp [extendCoord,hi, sup]
  let f (x : K) : Z := ⟨e x.1,extendCoord Q L x.2.val,
    liftModelPoint Q L s χ ι hM hs hc hrange fan F hJL v x.1 _ (fun i hi => by simp [extendCoord,hi])
      ((rest x.2.val).symm ▸ x.2.property)⟩
  let g (x : Z) : K := ⟨e.symm x.1,fun j => x.2.val j.val,restrictModelPoint Q L s χ ι hM hs hc hrange fan F
    hJL v descent _ x.2.val ((einv x.1).symm ▸ x.2.property)⟩
  let h : K ≃ₜ Z := {
    toFun := f
    invFun := g
    left_inv := fun ⟨p,y⟩ => Sigma.ext (e.symm_apply_apply p)
      ((Subtype.heq_iff_coe_eq (fun z => by change PtK _ _ _ _ (e.symm (e p)) z ↔ _; rw [e.symm_apply_apply])).2 (rest y.val))
    right_inv := fun ⟨p,y⟩ => Sigma.ext (e.apply_symm_apply p)
      ((Subtype.heq_iff_coe_eq (fun z => by change PtU _ _ _ (e (e.symm p)).val z ↔ _; rw [e.apply_symm_apply])).2
        (extrest y.val (fun i hi => y.property.2.1 i (fun hh => hi (hJL i hh)))))
    continuous_toFun := continuous_sigma_iff.2 (fun p => by
      let V := {z : ↥L → ℝ // PtK s χ (jColour F) v p z}
      have cv : Continuous (fun z : V => extendCoord Q L z.val) := by
        apply continuous_pi
        intro i
        by_cases hi : i ∈ L
        · simp only [extendCoord,dif_pos hi]
          exact (continuous_apply (⟨i,hi⟩ : ↥L)).comp continuous_subtype_val
        · simp only [extendCoord,dif_neg hi]; exact continuous_const
      exact (continuous_sigmaMk (σ := fun k : ↥Wpar => {z // PtU Q F (ι v) k.val z}) (i := e p)).comp
        (cv.subtype_mk (p := PtU Q F (ι v) (ι p)) (fun z => (f ⟨p,z⟩).2.property)))
    continuous_invFun := continuous_sigma_iff.2 (fun p => by
      let V := {z : Q.B → ℝ // PtU Q F (ι v) p.val z}
      have cv : Continuous (fun z : V => fun j : ↥L => z.val j.val) :=
        continuous_pi (fun j => (continuous_apply j.val).comp continuous_subtype_val)
      exact (continuous_sigmaMk (σ := fun k : H => {z // PtK s χ (jColour F) v k z}) (i := e.symm p)).comp
        (cv.subtype_mk (p := PtK s χ (jColour F) v (e.symm p)) (fun z => (g ⟨p,z⟩).2.property))) }
  apply Nonempty.intro
  apply Homeomorph.symm
  apply Homeomorph.Quot.congr h
  intro x x'
  let Y := extendCoord Q L x.2.val
  have pt : PtU Q F (ι v) (ι x.1) Y := (f x).2.property
  have rel := relation_iff Q L s χ ι hM hs hc hrange fan F hJL v descent x.1 x'.1 Y pt
  rw [show (fun j : ↥L => Y j.val) = x.2.val from rest _] at rel
  change (_ ∧ _) ↔ (Y = extendCoord Q L x'.2.val ∧ _)
  constructor
  · rintro ⟨eq,hd⟩
    exact ⟨congrArg (extendCoord Q L) eq,rel.2 hd⟩
  · rintro ⟨eq,ht⟩
    have eq' := congrArg (fun z : Q.B → ℝ => fun j : ↥L => z j.val) eq
    exact ⟨(rest _).symm.trans (eq'.trans (rest _)),rel.1 ht⟩

include hM in
private theorem form_embed (r b : ↥L →₀ ℝ) : A (emb r) (emb b) = P r b := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc' => simp only [map_add,LinearMap.add_apply,ha,hc']
  | single i k =>
    rw [show Finsupp.single i k = k • (simpleRoot i : ↥L →₀ ℝ) by simp [simpleRoot]]
    simp only [map_smul,LinearMap.smul_apply]
    congr 1
    change A (Finsupp.mapDomain Subtype.val (simpleRoot i)) (Finsupp.mapDomain Subtype.val b) = _
    rw [F49.ProdApiAuxBlock.mapDomain_simpleRoot,F49.BaseApi.form_mapDomain _ hM]

private theorem parabolicMarker :
    ∃ e : Q.B →₀ ℝ, (∀ i ∈ L, grp Q (Q.cs.simple i) (lam Q e) = lam Q e) ∧
      ∀ r ∈ positiveRoots Q.cs, 0 ≤ rayPair5 Q r e ∧
        (rayPair5 Q r e = 0 → ∀ j ∉ L, r j = 0) := by
  classical
  let e : Q.B →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i => if i ∈ L then 0 else if Q.chi.colour i then 2 else -2)
  have coord (i : Q.B) : form4 Q (simpleRoot i) (lam Q e) = if i ∈ L then 0 else 1 := by
    rw [projection3_pairing]
    by_cases hi : i ∈ L <;> cases hc' : Q.chi.colour i <;> norm_num [e,hi,hc']
  refine ⟨e,fun i hi => F8.CH.simple_apply_of_form_eq_zero Q.cs ((coord i).trans (if_pos hi)),?_⟩
  intro r hr
  have eval : rayPair5 Q r e = ∑ i : Q.B, r i * (if i ∈ L then 0 else 1) := by
    change form4 Q r (lam Q e) = _
    conv_lhs => rw [←simple_decomp4 r,map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,LinearMap.smul_apply,smul_eq_mul,coord]
  have nn (i : Q.B) : 0 ≤ r i * (if i ∈ L then 0 else 1) := by split <;> simp [hr.2 i]
  rw [eval]
  exact ⟨Finset.sum_nonneg (fun i _ => nn i),fun h j hj => by
    simpa [hj] using (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 h j (Finset.mem_univ j)⟩

include hM hs hc hrange in
/-- Theorem ST in group form for every ambient cluster face, including reducible parabolics. -/
theorem carrierStabilizers (fan : CambrianChamberFan4) (contr : SHARDCONTR) (one : SHARDONE)
    (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ D ∈ gammaC χ, (∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) →
      RootRelint3 D (∑ a ∈ T, t a • a.subtypeDomain (· ∈ L))) ∧
      ∀ g : H, (∀ a ∈ T, grp Q (ι g) (lam Q a) = lam Q a) ↔
        ∀ b ∈ D, F16.CoxeterSystem.geometricRepresentation s g (LamK s χ b) = LamK s χ b := by
  classical
  obtain ⟨D,hD,car,le⟩ := carrierStabilizerLe Q L s χ ι hM hs hc hrange fan T hT
  refine ⟨D,hD,car,fun g => ⟨?_,le g⟩⟩
  intro fixed b hb
  obtain ⟨x,rel,generic⟩ := genericCarrier Q T hT
  obtain ⟨t,ht,sum⟩ := rel
  have weights : ∑ a ∈ T, t a • lam Q a = lam Q x := by
    change _ = lamLin4 Q x
    rw [←sum,map_sum]
    simp only [map_smul]
    rfl
  have fx : grp Q (ι g) (lam Q x) = lam Q x := by
    rw [←weights,map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul,fixed a ha]
  obtain ⟨w,hw,bottom⟩ := orientedChamber Q x false
  have bot (r) (hr : r ∈ positiveRoots Q.cs) : negRoot4 Q.cs w r ↔ rayPair5 Q r x < 0 := by
    simpa only [Bool.false_eq_true,and_false,or_false] using bottom r hr
  obtain ⟨e,fe,marker⟩ := parabolicMarker Q L
  obtain ⟨n,_,bound⟩ := largeShift Q x e
  let z := n • x + e
  have sign (j : Q.B) : 0 ≤ chamberPair5 Q w j z ∧ (chamberPair5 Q w j z = 0 →
      chamberPair5 Q w j x = 0 ∧ chamberPair5 Q w j e = 0) := by
    have nx : 0 ≤ chamberPair5 Q w j x := hw j
    change 0 ≤ chamberPair5 Q w j (n • x + e) ∧ _
    have eq : chamberPair5 Q w j z = n*chamberPair5 Q w j x + chamberPair5 Q w j e := by
      dsimp only [z]; rw [map_add,map_smul,smul_eq_mul]
    change 0 ≤ chamberPair5 Q w j z ∧ _
    rw [eq]
    rcases nx.eq_or_lt with hz|hp
    · have nn := (marker _ (simplePositiveAtBottom Q x w bot j hz.symm)).1
      rw [←hz,mul_zero,zero_add]
      exact ⟨nn,fun h => ⟨rfl,h⟩⟩
    · have pos := shiftPositive (bound _ ⟨w,j,rfl⟩ hp.ne') hp
      exact ⟨pos.le,fun h => (pos.ne' h).elim⟩
  have fz : grp Q (ι g) (lam Q z) = lam Q z := by
    have fe' := parabolic_fixes Q L fe (g := ι g) (hrange ▸ (show ι g ∈ ι.range from ⟨g,rfl⟩))
    change grp Q (ι g) (lamLin4 Q (n • x + e)) = lamLin4 Q (n • x + e)
    simp only [map_add,map_smul]
    rw [show grp Q (ι g) (lamLin4 Q x) = lamLin4 Q x from fx,
      show grp Q (ι g) (lamLin4 Q e) = lamLin4 Q e from fe']
  apply Finsupp.mapDomain_injective (f := (Subtype.val : ↥L → Q.B)) Subtype.val_injective
  rw [← F49.BaseApi.transport_apply Q.cs s Subtype.val hM ι hs]
  apply fixesFromWalls Q w (ι g) (lam Q z) _ (fun j => (sign j).1) fz
  intro j zero
  obtain ⟨hx,he⟩ := (sign j).2 zero
  let β := grp Q w (simpleRoot j)
  have pos := simplePositiveAtBottom Q x w bot j hx
  obtain ⟨ρ,hρ,embed⟩ := F58.LinkJ0Api.descent_J0 Q.cs (Finset.univ \ L) s
    Subtype.val Subtype.val_injective (by simp) hM β pos (fun k hk => (marker β pos).2 he k (Finset.mem_sdiff.mp hk).2)
  have asc : Q.cs.length w < Q.cs.length (w*Q.cs.simple j) := by
    rcases (Q.cs.length_mul_simple_ne w j).lt_or_gt with h|h
    · exact ((F8.root_nonneg_or_nonpos Q.cs β pos.1).2 ⟨pos.2,F8.nonpos_of_length_gt Q.cs w j h⟩).elim
    · exact h
  have wall : lam Q x ∈ coverFacet Q.cs w (w*Q.cs.simple j) := by
    refine ⟨hw,fun k => ?_⟩
    change 0 ≤ chamberPair5 Q (w*Q.cs.simple j) k x
    rw [chamberPairSimple5,hx,mul_zero,sub_zero]
    exact hw k
  have sep := carrierWallUncontracted Q fan T hT x ⟨t,ht,sum⟩ w hw bot j (generic β pos hx)
  have orth := projectedWallCarrier Q L s χ ι hM hs hc hrange fan contr one T t D hD (car t ht)
    ρ hρ w j asc embed.symm sep (weights.symm ▸ wall) b hb
  change A β (emb (LamK s χ b)) = 0
  rw [←embed]
  exact (form_embed Q L hM ρ (LamK s χ b)).trans orth

include hM hs hc hrange in
private theorem modelDescent (fan : CambrianChamberFan4) (contr : SHARDCONTR) (one : SHARDONE)
    (F : Refl) (u : Q.G) (hJL : ∀ j, InJ Q F j → j ∈ L) :
    StabilizerDescent Q L s χ ι F u := by
  intro p T E y point adm rel hE relE g fixed
  obtain ⟨D,hD,car,stab⟩ := carrierStabilizers Q L s χ ι hM hs hc hrange fan contr one T adm.1
  obtain ⟨t,ht,eq⟩ := rel
  let Y := ∑ a ∈ T, t a • lam Q a
  have out (i) (hi : i ∉ L) : Y i = 0 := (congrFun eq i).trans (point.2.1 i (fun h => hi (hJL i h)))
  have rest := restrictedSum Q L s χ hM hc T t Y rfl out
  have relD := (weights_rel s χ D _).2 (car t ht)
  rw [rest,show ⇑(Y.subtypeDomain (· ∈ L)) = fun j : ↥L => y j.val from funext (fun j => congrFun eq j.val)] at relD
  obtain rfl := weights_unique s χ hE hD relE relD
  exact (stab g).1 fixed

-- Chart comparison

end Chart

end HXLD7HAux

example (e : HXRF.R_Ext) (t : LSTOPK.TOPINV) (c : LSLD7H.COMPARE) : HXRF.FirstGood :=
  HXLD7Aux.firstGood_of_realizations e t c

theorem LSLD7H.unitProof_LD7HOMEO : LSLD7H.UNIT_LD7HOMEO := by
  intro mu mk fan contr one Q F u L b hn mixed hb core hJL H inst fin N s χ ι hM hc hs hi hr v hv
  subst u
  obtain ⟨left⟩ := mu Q F (ι v) L b hn mixed hb core hJL
  obtain ⟨right⟩ := mk Q F (ι v) L hn mixed hJL s χ ι hM hc hs hi hr v rfl
  obtain ⟨mid⟩ := HXLD7HAux.modelQuotientOfDescent Q L s χ ι hM hs hc hr fan F hJL hi v
    (HXLD7HAux.modelDescent Q L s χ ι hM hs hc hr fan contr one F (ι v) hJL)
  exact ⟨(left.trans mid).trans right.symm⟩

theorem LSLD7.unitProof_LD7 : LSLD7.UNIT_LD7 := by
  intro ext contr one fan topInv
  exact HXLD7Aux.firstGood_of_realizations ext topInv
    (LSLD7H.unitProof_LD7HOMEO LSLD7M.unitProof_LD7MODEL.1 LSLD7M.unitProof_LD7MODEL.2 fan contr one)

namespace LSLD7R

/-- 8.15, CambrianChamberFan4 (Reading-Speyer 2009, Thm 9.1). -/
def UNIT_LD7R : Prop :=
  LSCAMBK.SHARDCONTR → LSCAMBK.SHARDONE → HXRF.U22tAux.CambrianChamberFan4 → LSTOPK.TOPINV → HXRF.FirstGood

end LSLD7R

theorem LSLD7R.unitProof_LD7R : LSLD7R.UNIT_LD7R := fun c o f t =>
  LSLD7.unitProof_LD7 HXRF.unitProof_R_Ext c o f t
