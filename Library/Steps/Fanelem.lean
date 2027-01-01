/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m
public import Library.Steps.Fancuts
public import Library.Steps.Fanfix
public import Library.Steps.Fanperron
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANELEM

open F16 FANCHAR

/-- `l` is a word of the alternating product of `k` factors that starts with the class of the colour `e`: `l` is a list of `k` blocks one after the other;
the blocks belong to the colours `e, !e, e, ...`, and the block of a colour lists each node of this colour exactly once, in any order. -/
def AltWord {B : Type} (colour : B → Bool) : Bool → ℕ → List B → Prop
  | _, 0, l => l = []
  | e, k + 1, l => ∃ p q : List B, l = p ++ q ∧ p.Nodup ∧ (∀ i, i ∈ p ↔ colour i = e) ∧ AltWord colour (!e) k q

/-- Section 1.1 (row 86 of the cover table): the diagram of `W` is a tree; so a colouring of the nodes without an edge inside a class exists, and every colouring `χ` is of this kind. -/
def TREE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    (coxeterGraph M).IsTree ∧ Nonempty (Bicolouring cs) ∧ ∀ (χ : Bicolouring cs) (i j : B), (coxeterGraph M).Adj i j → χ.colour i ≠ χ.colour j

/-- Section 2.1 (row 188): each alternating product of at most `h` factors gives a reduced word, when each factor is written out (in any order inside a factor). -/
def WORDS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (e : Bool) (k : ℕ), k ≤ χ.order → (∃ l, AltWord χ.colour e k l) ∧
      ∀ l, AltWord χ.colour e k l → cs.wordProd l = altProd (χ.prod e) (χ.prod (!e)) k ∧ cs.IsReduced l

/-- Section 4.2 (row 586, first sentence): each cut space has finite dimension. -/
def FINCUT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∀ s : ℤ, Module.Finite ℝ (cut χ a a' G s)

section Quotient
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The sum `⊕_s V_s` of all cut spaces, `s ∈ ℤ`. -/
abbrev CutSum (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Type := DirectSum ℤ fun s => cut χ a a' G s

/-- The vector `w ∈ V_s` in the sum, at the place `s`. -/
noncomputable def inS (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) : cut χ a a' G s →ₗ[ℝ] CutSum χ a a' G :=
  DirectSum.lof ℝ ℤ (fun s => cut χ a a' G s) s

/-- `T` is the shift on `⊕_s V_s`: it maps `w ∈ V_s` to the shifted vector in `V_{s + h + 2}`. -/
def IsShift (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (CutSum χ a a' G)) : Prop :=
  ∀ (s : ℤ) (w : cut χ a a' G s) (w' : cut χ a a' G (s + ((χ.order : ℤ) + 2))), (w' : HH B) = shft B w → T (inS χ a a' G s w) = inS χ a a' G _ w'

/-- The quotient `V` of `⊕_s V_s` by the image of `T - 1`. -/
abbrev Quo (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (CutSum χ a a' G)) : Type := CutSum χ a a' G ⧸ LinearMap.range (T - 1)

/-- The class in the quotient `V` of the vector `w ∈ V_s`. -/
noncomputable def cl (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (CutSum χ a a' G)) (s : ℤ) : cut χ a a' G s →ₗ[ℝ] Quo χ a a' G T :=
  (LinearMap.range (T - 1)).mkQ ∘ₗ inS χ a a' G s

end Quotient

/-- Section 4.2 (row 586, second sentence). (1) The shift maps `V_s` onto `V_{s+L}`, `L = h + 2`. (2) There is exactly one shift `T` on `⊕_s V_s`. For this `T`:
(3) the natural map from `V_1 ⊕ ... ⊕ V_L` to the quotient `V` of `⊕_s V_s` by the image of `T - 1` is an isomorphism;
(4) the quotient `V` is isomorphic to the space `cutSeq` of the sequences `v` with `v s ∈ V_s` and `v (s + L) = shift (v s)`: the class of `w ∈ V_s` goes to the
sequence with the value `w` at `s` and the value `0` at each `t` with `t - s` not divisible by `L`; and under this isomorphism the operators "up" and "down" of the
space of sequences are the printed ones: they map the class of `w ∈ V_s` to the class of the projection of `w` to `V_{s+1}` and to `V_{s-1}`. -/
def QUOT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      (∀ s : ℤ, Submodule.map (shft B) (cut χ a a' G s) = cut χ a a' G (s + ((χ.order : ℤ) + 2))) ∧
      (∃! T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T) ∧
      ∀ T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T →
        (∃ f : (DirectSum {s : ℤ // 1 ≤ s ∧ s ≤ (χ.order : ℤ) + 2} fun s => cut χ a a' G s.1) ≃ₗ[ℝ] Quo χ a a' G T,
          ∀ s w, f (DirectSum.lof ℝ _ (fun s : {s : ℤ // 1 ≤ s ∧ s ≤ (χ.order : ℤ) + 2} => cut χ a a' G s.1) s w) = cl χ a a' G T s.1 w) ∧
        ∃ e : Quo χ a a' G T ≃ₗ[ℝ] cutSeq χ a a' G,
          (∀ (s : ℤ) (w : cut χ a a' G s), (e (cl χ a a' G T s w)).1 s = w ∧ ∀ t : ℤ, ¬ ((χ.order : ℤ) + 2) ∣ t - s → (e (cl χ a a' G T s w)).1 t = 0) ∧
          (∀ U : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → ∀ (s : ℤ) (w : cut χ a a' G s) (w' : cut χ a a' G (s + 1)),
            (w : HH B) - w' ∈ spB χ a a' G (Set.Iio (s + 1)) ⊔ spA χ a (Set.Ici (s + 1)) → U (e (cl χ a a' G T s w)) = e (cl χ a a' G T (s + 1) w')) ∧
          ∀ D : Module.End ℝ (cutSeq χ a a' G), IsDn χ a a' G D → ∀ (s : ℤ) (w : cut χ a a' G s) (w' : cut χ a a' G (s - 1)),
            (w : HH B) - w' ∈ spB χ a a' G (Set.Iio (s - 1)) ⊔ spA χ a (Set.Ici (s - 1)) → D (e (cl χ a a' G T s w)) = e (cl χ a a' G T (s - 1) w')

/-- Section 4.4 (row 706): `2 - Γ` is the Gram matrix of the simple roots (with `⟨α, α⟩ = 2`), and it is positive definite. -/
def GRAM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W], CoxeterSystem M W → IsIrreducible M →
    (∀ i j, ((2 : ℝ) • (1 : Matrix B B ℝ) - FANPERRON.Gam M) i j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) ∧
      ((2 : ℝ) • (1 : Matrix B B ℝ) - FANPERRON.Gam M).PosDef

section Orbit
variable {ι : Type} [DecidableEq ι]

/-- `O` is an atom: an orbit of the group `Θ` on the vertices that is a face of `Φ`. -/
def IsAtom (Θ : Type) [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)) (O : Finset ι) : Prop := O ∈ Φ ∧ ∃ v, (O : Set ι) = MulAction.orbit Θ v

/-- The faces of the orbit complex: the finite sets of atoms with a union that is a face of `Φ`. They are ordered by inclusion. -/
abbrev OrbFace (Θ : Type) [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)) : Type := {A : Finset (Finset ι) // (∀ O ∈ A, IsAtom Θ Φ O) ∧ A.biUnion id ∈ Φ}

/-- The `Θ`-invariant faces of `Φ`, ordered by inclusion. -/
abbrev InvFace (Θ : Type) [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)) : Type := {c : Finset ι // c ∈ Φ ∧ ∀ θ : Θ, c.image (fun v => θ • v) = c}

end Orbit

/-- `Φ` is any finite simplicial complex, and the group `Θ` acts on the vertices and maps faces to faces. (1) The union of atoms is an isomorphism from
the face poset of the orbit complex onto the poset of the `Θ`-invariant faces of `Φ`.

Source. The last sentence of Corollary 8.2 of the paper on the doubled cluster fan.

Hand proof. Let a group act on a finite simplicial complex X. If an orbit of vertices is a face, it is a minimal
nonempty invariant face; conversely a minimal invariant face contains the orbit of each of its vertices, which is a
face and invariant, and so is equal to it. Two orbits with a common point are equal. An invariant face is the disjoint
union of the orbits of its points, and each of these is a face. So the invariant faces correspond to the sets of
orbits whose union is a face, and inclusion of unions is inclusion of sets. This is the orbit complex.

Fidelity. The statement holds for any group that acts on any finite complex; the corollary uses it for CPF^(m)(W). It
also says that this definition agrees with the definition of the orbit complex by minimal invariant faces.
-/
def ORBIT : Prop :=
  (∀ (ι Θ : Type) [DecidableEq ι] [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)), (∅ ∈ Φ ∧ ∀ c ∈ Φ, ∀ d, d ⊆ c → d ∈ Φ) →
    (∀ (θ : Θ), ∀ c ∈ Φ, c.image (fun v => θ • v) ∈ Φ) → ∃ f : OrbFace Θ Φ ≃o InvFace Θ Φ, ∀ A, (f A).1 = A.1.biUnion id) ∧
  ∀ (ι Θ : Type) [LinearOrder ι] [Group Θ] [MulAction Θ ι] (Φ : Finset (Finset ι)), F1.IsComplex Φ → (∀ (θ : Θ), ∀ c ∈ Φ, c.image (fun v => θ • v) ∈ Φ) →
    ∀ S : Finset (AtomOf ι), S ∈ ROTCM.orbitS Φ (FANFIX.maps Θ ι) ↔ (∀ O ∈ S, IsAtom Θ Φ O.val) ∧ S.biUnion AtomOf.val ∈ Φ

/-- Source. Steps towards Proposition 4.4, Theorem 4.10 and Remark 4.12, and the last sentence of Corollary 8.2, of the
paper on the doubled cluster fan. It is the conjunction of TREE, WORDS, FINCUT, QUOT, GRAM and ORBIT.

Hand proof. TREE: the Coxeter diagram of a finite irreducible group is a tree. WORDS: an alternating word of k <= h
blocks is, up to the order inside the blocks, a prefix of a reduced word of length nh/2, so it is reduced. FINCUT: rho
is injective on each cut space V_s and has values in V, so V_s has finite dimension. QUOT: the shift maps V_s onto
V_(s+L). So the space of the lifts modulo the shift is the direct sum of L consecutive cut spaces, or the space of
sequences that are periodic under the shift. The operators Up and Dn agree with those of the paper: their difference
lies in a cut space and in the sum of the two half spaces that meet it in 0. GRAM: the matrix 2 - Gamma of the diagram
has entries 2 <alpha_i, alpha_j> for unit roots, and the invariant form is positive definite; so 2 - Gamma is positive
definite. ORBIT: see its statement above.

Fidelity. For Proposition 4.4 the unit gives the finite-dimensional space on which the determinant is taken; for
Theorem 4.10 the finite dimension and the positive definite matrix; for Remark 4.12 the agreement of the operators.
The main claims of these three statements are other theorems.
-/
def UNIT_FANELEM : Prop := TREE ∧ WORDS ∧ FINCUT ∧ QUOT ∧ GRAM ∧ ORBIT

end FANELEM

namespace FANELEM

open F16 FANCHAR

/-! ### the diagram is a tree -/

theorem comm_of_two {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {i j : B} (h : M i j = 2) : Commute (cs.simple i) (cs.simple j) := by
  have h1 := cs.simple_mul_simple_pow i j
  rw [h, pow_two] at h1
  have h2 : (cs.simple i * cs.simple j)⁻¹ = cs.simple i * cs.simple j := inv_eq_of_mul_eq_one_left h1
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
  exact h2.symm

theorem pf_TREE : TREE := by
  intro B W _ _ M _ _ cs hM
  refine ⟨⟨hM.2, F16.Glue.coxeterGraph_isAcyclic cs⟩, ?_, fun χ i j h => F26.Glue.colour_ne_of_adj (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) h⟩
  obtain ⟨c, hc⟩ := F16.Glue.exists_bipartition cs
  refine ⟨⟨c, fun i j h => ?_⟩⟩
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact comm_of_two cs (hc i j hij h)

/-! ### alternating products with at most `h` factors -/

section Words
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

theorem altProd_eq {G : Type} [Monoid G] (k : ℕ) : ∀ x y : G, F9.altProd x y k = F16.altProd x y k := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro x y; change x * F9.altProd y x k = x * F16.altProd y x k; rw [ih]

theorem alt_awList (χ : F26.Bicolouring cs) (k : ℕ) : ∀ e, AltWord χ.colour e k (F26.awList χ e k) := by
  induction k with
  | zero => intro e; rfl
  | succ k ih => intro e; exact ⟨_, _, F26.Glue.awList_succ χ e k, F26.Glue.nodup_classList χ e, F26.Glue.mem_classList χ e, ih _⟩

/-- every alternating word has the length and the product of the word of the library -/
theorem alt_same (χ : F26.Bicolouring cs) (k : ℕ) : ∀ e l, AltWord χ.colour e k l →
    l.length = (F26.awList χ e k).length ∧ cs.wordProd l = cs.wordProd (F26.awList χ e k) := by
  induction k with
  | zero => intro e l h; rw [show l = [] from h]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rintro e l ⟨p, q, rfl, hn, hp, hq⟩
    obtain ⟨h1, h2⟩ := ih _ q hq
    have hperm : p.Perm (F26.classList χ e) := (List.perm_ext_iff_of_nodup hn (F26.Glue.nodup_classList χ e)).2 fun i => by
      rw [hp, F26.Glue.mem_classList]
    have hprod : cs.wordProd p = cs.wordProd (F26.classList χ e) := by
      unfold CoxeterSystem.wordProd
      refine (hperm.map cs.simple).prod_eq' ?_
      rw [List.pairwise_map]
      exact List.pairwise_of_forall_mem_list fun i hi j hj => χ.comm i j (((hp i).1 hi).trans ((hp j).1 hj).symm)
    rw [F26.Glue.awList_succ, List.length_append, List.length_append, cs.wordProd_append, cs.wordProd_append, h1, h2, hperm.length_eq, hprod]
    exact ⟨rfl, rfl⟩

theorem awList_prefix (χ : F26.Bicolouring cs) (m k : ℕ) : ∀ e, ∃ r, F26.awList χ e (k + m) = F26.awList χ e k ++ r := by
  induction k with
  | zero => intro e; exact ⟨F26.awList χ e (0 + m), rfl⟩
  | succ k ih =>
    intro e
    obtain ⟨r, hr⟩ := ih (!e)
    exact ⟨r, by rw [Nat.succ_add, F26.Glue.awList_succ, F26.Glue.awList_succ, hr, List.append_assoc]⟩

end Words

theorem pf_WORDS : WORDS := by
  intro B W _ _ M _ _ cs hM χ e k hk
  let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  refine ⟨⟨_, alt_awList χ' k e⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := alt_same χ' k e l hl
  have hred : cs.IsReduced (F26.awList χ' e k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨r, hr⟩ := awList_prefix χ' m k e
    have h3 : cs.IsReduced (F26.awList χ' e (k + m)) := by
      rw [← hm]; exact F26.hred cs hM χ' e
    rw [hr] at h3
    have h4 := h3.take (F26.awList χ' e k).length
    rwa [List.take_left] at h4
  refine ⟨?_, ?_⟩
  · rw [h2, F26.Glue.wordProd_awList, altProd_eq]; rfl
  · unfold CoxeterSystem.IsReduced at hred ⊢; rw [h1, h2, hred]

/-! ### the cut spaces have finite dimension -/

theorem pf_FINCUT : FINCUT := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG s
  have h := (FANCUTS.unitProof_FANCUTS.1 B W M cs hM χ a a' ha ha' G hG).2 s
  refine Module.Finite.of_injective ((FANCUTS.rhoV χ a).domRestrict (cut χ a a' G s)) ?_
  rw [injective_iff_map_eq_zero]
  exact fun w hw => Subtype.ext (h w.1 w.2 hw)

/-! ### the Gram matrix -/

theorem gram_entry {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (i j : B) :
    ((2 : ℝ) • (1 : Matrix B B ℝ) - FANPERRON.Gam M) i j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  unfold FANPERRON.Gam
  rw [Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp [F16.Glue.geometricForm_simpleRoot_self]
  · simp [h]

theorem pf_GRAM : GRAM := by
  intro B W _ _ M _ _ cs hM
  refine ⟨gram_entry M, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, gram_entry, gram_entry, star_trivial, F16.Glue.geometricForm_comm]
  · have hv : (∑ i, x i • (simpleRoot i : B →₀ ℝ)) ≠ 0 := by
      intro h; apply hx; ext j
      have := DFunLike.congr_fun h j
      simpa [simpleRoot, Finsupp.finsetSum_apply, Finsupp.single_apply] using this
    have h1 := F16.Glue.geometricForm_pos cs _ hv
    have h2 : star x ⬝ᵥ ((2 : ℝ) • (1 : Matrix B B ℝ) - FANPERRON.Gam M).mulVec x =
        2 * F16.CoxeterMatrix.geometricForm M (∑ i, x i • (simpleRoot i : B →₀ ℝ)) (∑ i, x i • (simpleRoot i : B →₀ ℝ)) := by
      simp only [dotProduct, Matrix.mulVec, gram_entry, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, star_trivial,
        Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2]; positivity

/-! ### the orbit complex of a group on any finite complex -/

section Orb
variable {ι Θ : Type} [DecidableEq ι] [Group Θ] [MulAction Θ ι] {Φ : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem atom_mem {O : Finset ι} {v : ι} (hv : (O : Set ι) = MulAction.orbit Θ v) (x : ι) : x ∈ O ↔ x ∈ MulAction.orbit Θ v := by rw [← hv]; exact Iff.rfl

omit [DecidableEq ι] in
theorem atom_unique {O O' : Finset ι} (h : IsAtom Θ Φ O) (h' : IsAtom Θ Φ O') {x : ι} (hx : x ∈ O) (hx' : x ∈ O') : O = O' := by
  obtain ⟨-, v, hv⟩ := h
  obtain ⟨-, v', hv'⟩ := h'
  apply Finset.coe_injective
  rw [hv, hv', ← MulAction.orbit_eq_iff.2 ((atom_mem hv x).1 hx), ← MulAction.orbit_eq_iff.2 ((atom_mem hv' x).1 hx')]

omit [DecidableEq ι] in
theorem atom_smul {O : Finset ι} (h : IsAtom Θ Φ O) (θ : Θ) {x : ι} (hx : x ∈ O) : θ • x ∈ O := by
  obtain ⟨-, v, hv⟩ := h
  rw [atom_mem hv] at hx ⊢
  exact (MulAction.orbit_eq_iff.2 hx) ▸ MulAction.mem_orbit x θ

theorem union_invariant {A : Finset (Finset ι)} (hA : ∀ O ∈ A, IsAtom Θ Φ O) (θ : Θ) : (A.biUnion id).image (fun v => θ • v) = A.biUnion id := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (Finset.card_image_of_injective _ (MulAction.injective θ)).ge
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨O, hO, hyO⟩ := Finset.mem_biUnion.1 hy
  exact Finset.mem_biUnion.2 ⟨O, hO, atom_smul (hA O hO) θ hyO⟩

open Classical in
theorem face_union (hΦ : ∀ c ∈ Φ, ∀ d, d ⊆ c → d ∈ Φ) (c : InvFace Θ Φ) : ∃ A : OrbFace Θ Φ, A.1.biUnion id = c.1 := by
  obtain ⟨c, hc, hi⟩ := c
  have hin : ∀ θ : Θ, ∀ x ∈ c, θ • x ∈ c := fun θ x hx => by rw [← hi θ]; exact Finset.mem_image_of_mem _ hx
  let o : ι → Finset ι := fun v => c.filter fun x => x ∈ MulAction.orbit Θ v
  have ho : ∀ v ∈ c, (o v : Set ι) = MulAction.orbit Θ v := fun v hv => by
    ext x
    simp only [o, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨θ, rfl⟩ := h; exact hin θ v hv, h⟩⟩
  have hu : (c.image o).biUnion id = c := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨_, ⟨v, -, rfl⟩, hx⟩; exact (Finset.mem_filter.1 hx).1
    · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, Finset.mem_filter.2 ⟨hx, MulAction.mem_orbit_self x⟩⟩
  refine ⟨⟨c.image o, fun O hO => ?_, by rw [hu]; exact hc⟩, hu⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hO
  exact ⟨hΦ c hc _ (Finset.filter_subset _ _), v, ho v hv⟩

theorem union_le {A A' : Finset (Finset ι)} (hA : ∀ O ∈ A, IsAtom Θ Φ O) (hA' : ∀ O ∈ A', IsAtom Θ Φ O) (h : A.biUnion id ⊆ A'.biUnion id) : A ⊆ A' := by
  intro O hO
  obtain ⟨-, v, hv⟩ := hA O hO
  have hvO : v ∈ O := (atom_mem hv v).2 (MulAction.mem_orbit_self v)
  obtain ⟨O', hO', hvO'⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨O, hO, hvO⟩))
  rw [atom_unique (hA O hO) (hA' O' hO') hvO hvO']; exact hO'

end Orb

theorem pf_ORBIT : ORBIT := by
  refine ⟨?_, ?_⟩
  · intro ι Θ _ _ _ Φ hcx _
    let g : OrbFace Θ Φ → InvFace Θ Φ := fun A => ⟨A.1.biUnion id, A.2.2, union_invariant A.2.1⟩
    have hle : ∀ A A' : OrbFace Θ Φ, g A ≤ g A' ↔ A ≤ A' := fun A A' =>
      ⟨fun h => union_le A.2.1 A'.2.1 h, fun h => Finset.biUnion_subset_biUnion_of_subset_left _ h⟩
    have hinj : Function.Injective g := fun A A' h => le_antisymm ((hle A A').1 h.le) ((hle A' A).1 h.ge)
    have hsur : Function.Surjective g := fun c => by
      obtain ⟨A, hA⟩ := face_union hcx.2 c
      exact ⟨A, Subtype.ext hA⟩
    exact ⟨⟨Equiv.ofBijective g ⟨hinj, hsur⟩, fun {A A'} => hle A A'⟩, fun A => rfl⟩
  · intro ι Θ _ _ _ Φ hcx _ S
    have hat : ∀ a : Finset ι, a ∈ ROTCM.atomsS Φ (FANFIX.maps Θ ι) ↔ IsAtom Θ Φ a := by
      intro a
      rw [ROTCM.mem_atomsS, FANFIX.inv_maps]
      constructor
      · rintro ⟨h1, ⟨v, hv⟩, h2, h3⟩
        obtain ⟨A, hA⟩ := face_union (Θ := Θ) hcx.2 ⟨a, h1, h2⟩
        obtain ⟨O, hO, hvO⟩ := Finset.mem_biUnion.1 (hA.symm ▸ hv : v ∈ A.1.biUnion id)
        have hOa : O ⊆ a := fun x hx => by rw [← show A.1.biUnion id = a from hA]; exact Finset.mem_biUnion.2 ⟨O, hO, hx⟩
        have h4 := h3 O (A.2.1 O hO).1 hOa ⟨v, hvO⟩ (FANFIX.inv_maps.2 fun θ => by
          have := union_invariant (A := {O}) (fun O' h => by rw [Finset.mem_singleton.1 h]; exact A.2.1 O hO) θ
          rwa [Finset.singleton_biUnion] at this)
        rw [← h4]; exact A.2.1 O hO
      · intro h
        obtain ⟨h1, v, hv⟩ := id h
        refine ⟨h1, ⟨v, (atom_mem hv v).2 (MulAction.mem_orbit_self v)⟩, fun θ => ?_, fun t _ hts ⟨x, hx⟩ ht => Finset.Subset.antisymm hts fun y hy => ?_⟩
        · have := union_invariant (A := {a}) (fun O' h' => by rw [Finset.mem_singleton.1 h']; exact h) θ
          rwa [Finset.singleton_biUnion] at this
        · have h2 := (atom_mem hv y).1 hy
          rw [← MulAction.orbit_eq_iff.2 ((atom_mem hv x).1 (hts hx))] at h2
          obtain ⟨θ, rfl⟩ := h2
          exact ROTCM.inv_mem ht ⟨θ, rfl⟩ hx
    rw [ROTCM.mem_orbitS]
    refine and_congr_left fun _ => ⟨fun h O hO => (hat _).1 (ROTCM.atom_val (h hO)), fun h O hO => ?_⟩
    exact Finset.mem_map.2 ⟨O.val, (hat _).2 (h O hO), rfl⟩

/-! ### the quotient of the sum of the cut spaces -/

section Quot
open Module VIII11M
open HXT41 (levIdx)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {hM : IsIrreducible M} {a a' : B → B →₀ ℝ} {G : Matrix B B ℝ} {bA bB : Basis (B × ℤ) ℝ (HH B)} (S : FANCUTS.Setup cs χ hM a a' G bA bB)

local notation "LL" => ((χ.order : ℤ) + 2)
local notation "VS" => VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)

include S in
theorem seq_eq : cutSeq χ a a' G = VS := by
  ext w
  exact ⟨fun h => ⟨fun s => (S.cut s _).1 (h.1 s), h.2⟩, fun h => ⟨fun s => (S.cut s _).2 (h.1 s), h.2⟩⟩

include S in
theorem map_shft (s : ℤ) : Submodule.map (shft B) (cut χ a a' G s) = cut χ a a' G (s + LL) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have := inv_sig S.hd ((S.cut s v).1 hv) 1
    rw [one_mul, sig_1 S.hd] at this
    exact (S.cut _ _).2 this
  · intro hw
    have := inv_sig S.hd ((S.cut _ w).1 hw) (-1)
    refine ⟨sig bA (-1) w, (S.cut s _).2 ?_, ?_⟩
    · rwa [show s + LL + -1 * LL = s by ring] at this
    · rw [← sig_1 S.hd, sig_add, neg_add_cancel, sig_0]

omit [DecidableEq B] [Finite W] in
theorem sum_ext {X : Type} [AddCommGroup X] [Module ℝ X] {f g : CutSum χ a a' G →ₗ[ℝ] X} (h : ∀ s w, f (inS χ a a' G s w) = g (inS χ a a' G s w)) : f = g :=
  DirectSum.linearMap_ext ℝ fun s => LinearMap.ext fun w => h s w

include S in
theorem shift_unique : ∃! T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T := by
  have hm : ∀ s, ∀ w ∈ cut χ a a' G s, shft B w ∈ cut χ a a' G (s + LL) := fun s w hw => by
    rw [← map_shft S]; exact Submodule.mem_map_of_mem hw
  refine ⟨DirectSum.toModule ℝ ℤ _ fun s => inS χ a a' G (s + LL) ∘ₗ (shft B).restrict (hm s), fun s w w' e => ?_, fun T hT => sum_ext fun s w => ?_⟩
  · unfold inS
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    exact congrArg _ (Subtype.ext e.symm)
  · rw [hT s w ⟨shft B w, hm s _ w.2⟩ rfl]
    conv_rhs => unfold inS
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    rfl

include S in
theorem range_eq {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) : LinearMap.range (T - 1) = Rl (cut χ a a' G) (shft B) LL := by
  apply le_antisymm
  · have h0 : (Rl (cut χ a a' G) (shft B) LL).mkQ ∘ₗ (T - 1) = 0 := sum_ext fun s w => by
      have hw : shft B w ∈ cut χ a a' G (s + LL) := by rw [← map_shft S]; exact Submodule.mem_map_of_mem w.2
      rw [LinearMap.comp_apply, LinearMap.sub_apply, hT s w ⟨_, hw⟩ rfl, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨s, w, _, rfl, rfl⟩
    rintro _ ⟨x, rfl⟩
    have := LinearMap.congr_fun h0 x
    rwa [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, w, w', e, rfl⟩
    exact ⟨inS χ a a' G s w, by rw [LinearMap.sub_apply, hT s w w' e]; rfl⟩

noncomputable def mid : Qo (cut χ a a' G) (shft B) LL ≃ₗ[ℝ] VS :=
  LinearEquiv.ofBijective (f1 S.hd (j := LinearMap.id) (p := LinearMap.id) (fun _ => rfl) S.cut (fun _ _ _ => rfl) (fun _ => rfl))
    ⟨Function.LeftInverse.injective (g := g1 (j := LinearMap.id) S.cut (shft B))
        fun x => g1_f1 S.hd (j := LinearMap.id) (p := LinearMap.id) (fun _ => rfl) S.cut (fun _ _ _ => rfl) (fun _ => rfl) x,
      fun v => ⟨g1 (j := LinearMap.id) S.cut (shft B) v,
        f1_g1 S.hd (j := LinearMap.id) (p := LinearMap.id) (fun _ => rfl) S.cut (fun _ _ _ => rfl) (fun _ => rfl) v⟩⟩

/-- the isomorphism of the printed quotient with the space of sequences -/
noncomputable def isoSeq {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) : Quo χ a a' G T ≃ₗ[ℝ] cutSeq χ a a' G :=
  (Submodule.quotEquivOfEq _ _ (range_eq S hT)).trans ((mid S).trans (LinearEquiv.ofEq _ _ (seq_eq S).symm))

theorem isoSeq_cl {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) (s : ℤ) (w : cut χ a a' G s) :
    (isoSeq S hT (cl χ a a' G T s w)).1 = (sq S.hd s w ((S.cut s _).1 w.2)).1 :=
  congrArg Subtype.val (f1_qc S.hd (j := LinearMap.id) (p := LinearMap.id) (Cu := cut χ a a' G) (Sh := shft B) (fun _ => rfl) S.cut (fun _ _ _ => rfl) (fun _ => rfl) s w)

/-- a sequence of the space is known from one value and its zeros -/
theorem seq_known {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) {s : ℤ} (w : cut χ a a' G s) (v : cutSeq χ a a' G) (h1 : v.1 s = w)
    (h2 : ∀ t, ¬ LL ∣ t - s → v.1 t = 0) : v = isoSeq S hT (cl χ a a' G T s w) := by
  have h := sq_eq S.hd ((S.cut s _).1 w.2) (v := ⟨v.1, by rw [← seq_eq S]; exact v.2⟩) h1 h2
  exact Subtype.ext ((congrArg Subtype.val h).trans (isoSeq_cl S hT s w).symm)

include S in
theorem compl0 {s : ℤ} {x : HH B} (hx : x ∈ cut χ a a' G s) (h : x ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) : x = 0 := by
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 h
  exact FANCUTS.compl_zero S.hd ((S.cut s x).1 hx) ((S.spb _ _).1 hy) ((S.spa _ _).1 hz) e.symm

include S in
theorem same {s : ℤ} {u x y : HH B} (hx : x ∈ cut χ a a' G s) (hy : y ∈ cut χ a a' G s) (h1 : u - x ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s))
    (h2 : u - y ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) : x = y := by
  have h3 := sub_mem h2 h1
  rw [sub_sub_sub_cancel_left] at h3
  exact sub_eq_zero.1 (compl0 S (sub_mem hx hy) h3)

theorem isoSeq_self {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) (s : ℤ) (w : cut χ a a' G s) : (isoSeq S hT (cl χ a a' G T s w)).1 s = w := by
  rw [isoSeq_cl, sq_self]

theorem isoSeq_off {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) (s : ℤ) (w : cut χ a a' G s) {t : ℤ} (ht : ¬ LL ∣ t - s) :
    (isoSeq S hT (cl χ a a' G T s w)).1 t = 0 := by
  rw [isoSeq_cl, sq_off S.hd _ _ ht]

theorem isoSeq_up {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) {U : Module.End ℝ (cutSeq χ a a' G)} (hU : IsUp χ a a' G U) (s : ℤ)
    (w : cut χ a a' G s) (w' : cut χ a a' G (s + 1)) (h : (w : HH B) - w' ∈ spB χ a a' G (Set.Iio (s + 1)) ⊔ spA χ a (Set.Ici (s + 1))) :
    U (isoSeq S hT (cl χ a a' G T s w)) = isoSeq S hT (cl χ a a' G T (s + 1) w') := by
  refine seq_known S hT w' _ ?_ fun t ht => ?_
  · have h1 := hU (isoSeq S hT (cl χ a a' G T s w)) (s + 1)
    rw [add_sub_cancel_right, isoSeq_self] at h1
    exact same S ((U _).2.1 _) w'.2 h1 h
  · have h1 := hU (isoSeq S hT (cl χ a a' G T s w)) t
    rw [isoSeq_off S hT s w (by rwa [show t - 1 - s = t - (s + 1) by ring])] at h1
    exact same S ((U _).2.1 _) (zero_mem _) h1 (by rw [sub_zero]; exact zero_mem _)

theorem isoSeq_dn {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) {D : Module.End ℝ (cutSeq χ a a' G)} (hD : IsDn χ a a' G D) (s : ℤ)
    (w : cut χ a a' G s) (w' : cut χ a a' G (s - 1)) (h : (w : HH B) - w' ∈ spB χ a a' G (Set.Iio (s - 1)) ⊔ spA χ a (Set.Ici (s - 1))) :
    D (isoSeq S hT (cl χ a a' G T s w)) = isoSeq S hT (cl χ a a' G T (s - 1) w') := by
  refine seq_known S hT w' _ ?_ fun t ht => ?_
  · have h1 := hD (isoSeq S hT (cl χ a a' G T s w)) (s - 1)
    rw [sub_add_cancel, isoSeq_self] at h1
    exact same S ((D _).2.1 _) w'.2 h1 h
  · have h1 := hD (isoSeq S hT (cl χ a a' G T s w)) t
    rw [isoSeq_off S hT s w (by rwa [show t + 1 - s = t - (s - 1) by ring])] at h1
    exact same S ((D _).2.1 _) (zero_mem _) h1 (by rw [sub_zero]; exact zero_mem _)

/-- the natural map from `V_1 ⊕ ... ⊕ V_L` to the quotient -/
noncomputable def natMap (T : Module.End ℝ (CutSum χ a a' G)) : (DirectSum {s : ℤ // 1 ≤ s ∧ s ≤ LL} fun s => cut χ a a' G s.1) →ₗ[ℝ] Quo χ a a' G T :=
  DirectSum.toModule ℝ _ _ fun s => cl χ a a' G T s.1

omit [DecidableEq B] [Finite W] in
theorem nat_lof (T : Module.End ℝ (CutSum χ a a' G)) (s : {s : ℤ // 1 ≤ s ∧ s ≤ LL}) (w : cut χ a a' G s.1) :
    natMap T (DirectSum.lof ℝ _ (fun s : {s : ℤ // 1 ≤ s ∧ s ≤ LL} => cut χ a a' G s.1) s w) = cl χ a a' G T s.1 w := by
  unfold natMap; rw [DirectSum.toModule_lof]

include S in
theorem nat_inj {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) : Function.Injective (natMap T) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DFinsupp.ext fun s => Subtype.ext ?_
  have key : (LinearMap.proj s.1 : (ℤ → HH B) →ₗ[ℝ] HH B) ∘ₗ (cutSeq χ a a' G).subtype ∘ₗ (isoSeq S hT).toLinearMap ∘ₗ natMap T =
      (cut χ a a' G s.1).subtype ∘ₗ DirectSum.component ℝ _ (fun s : {s : ℤ // 1 ≤ s ∧ s ≤ LL} => cut χ a a' G s.1) s := by
    refine DirectSum.linearMap_ext ℝ fun r => LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, nat_lof, LinearEquiv.coe_coe, Submodule.subtype_apply, LinearMap.proj_apply]
    by_cases h : r = s
    · subst h; rw [isoSeq_self, DirectSum.component.lof_self]
    · rw [isoSeq_off S hT _ _ fun hd => h ?_, DirectSum.component.of, dite_eq_right h]; · rfl
      obtain ⟨k, hk⟩ := hd
      have h1 := r.2; have h2 := s.2
      have hL : (0 : ℤ) < LL := by positivity
      have k1 : k < 1 := by by_contra hc; nlinarith
      have k2 : -1 < k := by by_contra hc; nlinarith
      have : k = 0 := by omega
      subst this
      exact Subtype.ext (by linarith)
  have h := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, hx, map_zero] at h
  exact h.symm

include S in
theorem nat_surj {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) : Function.Surjective (natMap T) := by
  have h1 : ∀ s w, cl χ a a' G T s w ∈ LinearMap.range (natMap T) := by
    intro s w
    have hL : (0 : ℤ) < LL := by positivity
    have e1 := Int.mul_ediv_add_emod (s - 1) LL
    let s0 : {s : ℤ // 1 ≤ s ∧ s ≤ LL} := ⟨(s - 1) % LL + 1, by have := Int.emod_nonneg (s - 1) hL.ne'; omega, by have := Int.emod_lt_of_pos (s - 1) hL; omega⟩
    have e2 : s - s0.1 = LL * ((s - 1) / LL) := by change s - ((s - 1) % LL + 1) = _; linarith
    let v := isoSeq S hT (cl χ a a' G T s w)
    refine ⟨DirectSum.lof ℝ _ (fun s : {s : ℤ // 1 ≤ s ∧ s ≤ LL} => cut χ a a' G s.1) s0 ⟨v.1 s0.1, v.2.1 _⟩, ?_⟩
    rw [nat_lof]
    refine ((isoSeq S hT).injective (seq_known S hT _ v rfl fun t ht => isoSeq_off S hT s w fun hd => ht ?_)).symm
    have := dvd_add hd (Dvd.intro _ e2.symm)
    rwa [sub_add_sub_cancel] at this
  intro q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← LinearMap.mem_range]
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of s w => exact h1 s w
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

end Quot

theorem pf_QUOT : QUOT := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG
  obtain ⟨bA, bB, S⟩ := FANCUTS.setup cs χ hM ha ha' hG
  refine ⟨map_shft S, shift_unique S, fun T hT => ⟨⟨LinearEquiv.ofBijective (natMap T) ⟨nat_inj S hT, nat_surj S hT⟩, nat_lof T⟩, isoSeq S hT,
    fun s w => ⟨isoSeq_self S hT s w, fun t ht => isoSeq_off S hT s w ht⟩, fun U hU => isoSeq_up S hT hU, fun D hD => isoSeq_dn S hT hD⟩⟩

theorem unitProof_FANELEM : UNIT_FANELEM := ⟨pf_TREE, pf_WORDS, pf_FINCUT, pf_QUOT, pf_GRAM, pf_ORBIT⟩

end FANELEM
