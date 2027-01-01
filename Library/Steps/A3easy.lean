/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m
public import Library.Steps.Rotlev
public import Library.Steps.Rowdim4
public import Library.Steps.R3even
public import Library.Steps.Oddlem
public import Library.Steps.Fusslink
public import Library.Steps.Rem3
public import Library.Steps.Flatsum
public import Library.Steps.Joinfl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace A3EASY

/-! ## Statement -/

open F1 F16 F18 FUSS P1OF R3EVEN FUSSRAY VIII11M P3HT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `K` is pure and shellable, of dimension `d - 1`. -/
def PSD {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℕ) : Prop := IsPure K ∧ SHL.Shellable K ∧ dim K = (d : ℤ) - 1

/-- The type of the vertices `[x; y]` of the print: a class is a set of pairs (place `x = (t, i)`, point `y`). -/
abbrev Vt (B : Type) : Type := Set ((ℤ × B) × (B →₀ ℝ))

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `Fix(w) = {x ∈ V : w x = x}`. -/
noncomputable def fixP (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) := LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id)

/-- `Fix(-w) = {x ∈ V : w x = -x}`. -/
noncomputable def fixN (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) := LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + LinearMap.id)

/-- The multiplicity of `z` as an eigenvalue of `w` on `V_ℂ = ℂ ⊗ V`. -/
noncomputable def mlt (cs : CoxeterSystem M W) (w : W) (z : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) z)

variable [Fintype B] {cs : CoxeterSystem M W}

/-- `st` is the map `i ↦ i*` of the print: `F_h α_i = -α_{i*}`, that is `α_{i*} = -w₀ α_i`. -/
def IsStar (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)

/-- `K` is the complex `CPF^(m)(W)` of the print: its faces are the finite sets of classes `[x; the sets `{[a; g l_a] : a ∈ C}`, `C` a cluster of `m`-labels). -/
def IsCPF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (K : Finset (Finset (Vt B))) : Prop :=
  ∀ F : Finset (Vt B), F ∈ K ↔ ∃ A ∈ Fcs χ st m, (F : Set (Vt B)) ⊆ A

/-- y]`: a bijection of the vertices, the faces correspond, it commutes with
`w ∈ W`; and with `S = fuS`, `L = mh + 2`: `S₁ = fuR^(L-m) S` (`s1`) and `S₂ = fuR^(L-m+1) S` (`s2`). -/
structure Dict [Finite W] (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ : FussVtx B → Vt B) : Prop where
  bij : Set.BijOn Φ (verts (cpfL cs χ m) : Set (FussVtx B)) (Vtx χ st m)
  face : ∀ F : Set (Vt B), (∃ A ∈ Fcs χ st m, F ⊆ A) ↔ ∃ f ∈ cpfL cs χ m, F = Φ '' (f : Set (FussVtx B))
  act : ∀ (w : W), ∀ v ∈ verts (cpfL cs χ m), Φ (fuAct cs w v) = Wa cs w (Φ v)
  rot : ∀ v ∈ verts (cpfL cs χ m), Rm χ st (Φ (fuR χ m v)) = Φ v
  s1 : ∀ v ∈ verts (cpfL cs χ m), S1 (Φ v) = Φ ((fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v))
  s2 : ∀ v ∈ verts (cpfL cs χ m), S2 χ st (Φ v) = Φ ((fuR χ m)^[m * χ.order + 2 - m + 1] (fuS χ m v))

end Defs

/-- **The model.** For `m ≥ 2` the map `i ↦ i*` exists and is unique, the complex `CPF^(m)(W)` on the classes `[x; y]` exists, and there is an isomorphism `Φ` from the vector model with
the formulas of `Dict`. -/
def MODEL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, IsStar χ st) ∧ ∀ st : B → B, IsStar χ st → (∃! K, IsCPF χ st m K) ∧ ∃ Φ, Dict χ st m Φ

/-- **The conjugacy.** Let `m ≥ 2` be even, `L = mh + 2` and `c = (L - m)/2`. For each isomorphism `Φ` of `Dict`, with `Ψ₁ = Φ fuR^c` and `Ψ₂ = Φ fuR^(c+1)`: So `S₁` is conjugate to `S`, and `S₂` to `S R`, by a power of the rotation. For every `w ∈ W` the orbit complexes
of `S₁ w` and of `S w` are isomorphic, and those of `S₂ w` and of `S R w`. -/
def CONJ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Even m →
    ∀ st : B → B, IsStar χ st →
      (∀ Φ, Dict χ st m Φ → ∀ v ∈ verts (cpfL cs χ m),
        S1 (Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2] v)) = Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2] (fuS χ m v)) ∧
        S2 χ st (Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2 + 1] v)) = Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2 + 1] (fuT χ m v))) ∧
      ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPF χ st m K → ∀ w : W,
        SimpIso (KG cs χ m (fuS χ m) ∅ w) (orbitC K fun v => S1 (Wa cs w v)) ∧ SimpIso (KG cs χ m (fuT χ m) ∅ w) (orbitC K fun v => S2 χ st (Wa cs w v))

/-- **Theorem D.2 (Both reflections at even `m`)**. Let `W` be finite irreducible, with either colouring, let `m ≥ 2` be even and let `w ∈ W`. The orbit complexes of `S₁ ∘ w` and of
`S₂ ∘ w` on `CPF^(m)(W)` are pure and shellable, of dimensions `dim Fix(w) - 1` and `dim Fix(-w) - 1`. (The linear order on the vertices is any one; it only serves to write down complexes.) -/
def THMD2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Even m →
    ∀ st : B → B, IsStar χ st → ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPF χ st m K → ∀ w : W,
      PSD (orbitC K fun v => S1 (Wa cs w v)) (Module.finrank ℝ (fixP cs w)) ∧ PSD (orbitC K fun v => S2 χ st (Wa cs w v)) (Module.finrank ℝ (fixN cs w))

/-- **for every reflection.** Let `m ≥ 2` be even and `L = mh + 2`. The reflections of the dihedral group of `R` and `S₁` are the maps `R^k S₁`; `S₂ = R^(L-1) S₁` is one of them.
On the vertices, `R^(2l) S₁ R^l = R^l S₁` and `R^(2l+1) S₁ R^(l+1) = R^(l+1) S₂`: a power of `R` conjugates `R^k S₁` to `S₁` for even `k` and to `S₂` for odd `k`. For every `w ∈ W` the orbit
complex of `R^k S₁ ∘ w` is pure and shellable, of dimension `dim Fix(w) - 1` for even `k` and `dim Fix(-w) - 1` for odd `k`. -/
def REFL57 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Even m →
    ∀ st : B → B, IsStar χ st →
      (∀ v ∈ Vtx χ st m, S2 χ st v = (Rm χ st)^[m * χ.order + 1] (S1 v) ∧
        ∀ l : ℕ, (Rm χ st)^[2 * l] (S1 ((Rm χ st)^[l] v)) = (Rm χ st)^[l] (S1 v) ∧
          (Rm χ st)^[2 * l + 1] (S1 ((Rm χ st)^[l + 1] v)) = (Rm χ st)^[l + 1] (S2 χ st v)) ∧
      ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPF χ st m K → ∀ (k : ℕ) (w : W),
        (Even k → PSD (orbitC K fun v => (Rm χ st)^[k] (S1 (Wa cs w v))) (Module.finrank ℝ (fixP cs w))) ∧
        (Odd k → PSD (orbitC K fun v => (Rm χ st)^[k] (S1 (Wa cs w v))) (Module.finrank ℝ (fixN cs w)))

/-- Let `m ≥ 2`, let `R` be the rotation, and let `s` be the multiplicity of `exp(2πi k/(mh + 2))` as an eigenvalue of `w`. The orbit complex of `R^k ∘ w` is pure of dimension `s - 1` and
Cohen-Macaulay over `ℤ`, and its reduced homology in degree `s - 1` is free of rank `(mh + 1)^s`
(and zero in the other degrees), and it is shellable for `k = 0` and for `s ≤ 2`. (`R^(mh+2) = 1`, so `k ≥ 0` gives each integer `k`.) -/
def ROT1838 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, IsStar χ st → ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPF χ st m K → ∀ (k : ℕ) (w : W),
      let O := orbitC K fun v => (Rm χ st)^[k] (Wa cs w v)
      let s := mlt cs w (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)))
      IsPure O ∧ IsCM O ∧ dim O = (s : ℤ) - 1 ∧ (k = 0 ∨ s ≤ 2 → SHL.Shellable O) ∧
      (Module.Free ℤ (homology O ((s : ℤ) - 1)) ∧ Module.Finite ℤ (homology O ((s : ℤ) - 1)) ∧ Module.finrank ℤ (homology O ((s : ℤ) - 1)) = (m * χ.order + 1) ^ s) ∧
      ∀ i : ℤ, i ≠ (s : ℤ) - 1 → Subsingleton (homology O i)

/-- The number `exp(2πi k/(h + 2))`. -/
noncomputable def zz (h k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / ((h : ℂ) + 2))

/-- The orbit complex of `R₀^k ∘ w` on `CPF(W)`; `F` is one of the two reflections, and `R₀ = F' F`. -/
noncomputable def OK (Q : CoxFactor) (F : Refl) (k : ℕ) (w : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  orbitC (cpf Q.cs Q.chi) fun v => (R0 Q F)^[k] (act Q.cs w v)

/-- The Coxeter matrix of `Q` is `m`, through the numbering `ν` of the nodes. -/
def OfType (Q : CoxFactor) {n : ℕ} (ν : Q.B ≃ Fin n) (m : Fin n → Fin n → ℕ) : Prop := ∀ k l, Q.M (ν.symm k) (ν.symm l) = m k l

/-- The element `s₁s₃s₂s₃s₄s₂` of a group of type `D₄` with the branch node 2 (`Fin 4` numbers the nodes from 0): a representative of the class `(| 2, 2)`. -/
noncomputable def w22 (Q : CoxFactor) (ν : Q.B ≃ Fin 4) : Q.G := Q.cs.wordProd (([0, 2, 1, 2, 3, 1] : List (Fin 4)).map ν.symm)

/-- Each finite irreducible `W` with a colouring, both rotations `R₀`, each `k` and `w`: the dimension of the orbit complex of `R₀^k ∘ w` is the multiplicity of `exp(2πi k/(h + 2))` as an
eigenvalue of `w`, minus 1. Now let `W` have the type `B₂`, `A₃`, `B₃` or `D₄`, and let `0 < k < h + 2` with `k ≠ (h + 2)/2`; in type `A₃` also `k = (h + 2)/2 = 3`. Then the multiplicity is at most 1, and each
orbit complex with a non-empty face has multiplicity 1 and dimension 0, except the class `(2, 2)` of `A₃` (the class of `s₁s₃`) at `k = 3` and the class `(| 2, 2)` of `D₄` (the elements of square `-1`) at
`k = 2` and `k = 6`: there the multiplicity is 2 and the dimension is 1. -/
def ROT1375 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl),
    (∀ (k : ℕ) (w : Q.G), dim (OK Q F k w) = (mlt Q.cs w (zz Q.chi.order k) : ℤ) - 1) ∧
    (∀ ν : Q.B ≃ Fin 2, OfType Q ν REM3.mB2 → Q.chi.order = 4 ∧ ∀ (k : ℕ) (w : Q.G), 0 < k → k < 6 → k ≠ 3 →
      mlt Q.cs w (zz 4 k) ≤ 1 ∧ ((∃ A ∈ OK Q F k w, A.Nonempty) → mlt Q.cs w (zz 4 k) = 1 ∧ dim (OK Q F k w) = 0)) ∧
    (∀ ν : Q.B ≃ Fin 3, OfType Q ν REM3.mB3 → Q.chi.order = 6 ∧ ∀ (k : ℕ) (w : Q.G), 0 < k → k < 8 → k ≠ 4 →
      mlt Q.cs w (zz 6 k) ≤ 1 ∧ ((∃ A ∈ OK Q F k w, A.Nonempty) → mlt Q.cs w (zz 6 k) = 1 ∧ dim (OK Q F k w) = 0)) ∧
    (∀ ν : Q.B ≃ Fin 3, OfType Q ν REM3.mA3 → Q.chi.order = 4 ∧ ∀ (k : ℕ) (w : Q.G), 0 < k → k < 6 →
      let ex := k = 3 ∧ IsConj (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) w
      (ex → mlt Q.cs w (zz 4 k) = 2 ∧ dim (OK Q F k w) = 1) ∧
      (¬ ex → mlt Q.cs w (zz 4 k) ≤ 1 ∧ ((∃ A ∈ OK Q F k w, A.Nonempty) → mlt Q.cs w (zz 4 k) = 1 ∧ dim (OK Q F k w) = 0))) ∧
    ∀ ν : Q.B ≃ Fin 4, OfType Q ν REM3.mD4 → Q.chi.order = 6 ∧
      (∀ w : Q.G, IsConj (w22 Q ν) w ↔ ∀ v, F16.CoxeterSystem.geometricRepresentation Q.cs w (F16.CoxeterSystem.geometricRepresentation Q.cs w v) = -v) ∧
      ∀ (k : ℕ) (w : Q.G), 0 < k → k < 8 → k ≠ 4 →
        let ex := (k = 2 ∨ k = 6) ∧ IsConj (w22 Q ν) w
        (ex → mlt Q.cs w (zz 6 k) = 2 ∧ dim (OK Q F k w) = 1) ∧
        (¬ ex → mlt Q.cs w (zz 6 k) ≤ 1 ∧ ((∃ A ∈ OK Q F k w, A.Nonempty) → mlt Q.cs w (zz 6 k) = 1 ∧ dim (OK Q F k w) = 0))

/-- Theorem D.2 with its model and the conjugacy for every reflection of the earlier paper on the shellability of reflection-fixed complexes. -/
def UNIT_A3EASY : Prop := MODEL ∧ CONJ ∧ THMD2 ∧ REFL57 ∧ ROT1838 ∧ ROT1375

end A3EASY

/-! ## Proofs -/

namespace A3EASY

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M

/-! ### Transport of a complex and of an orbit complex along a map that is one-to-one on the vertices -/

section Tr
variable {V U : Type} [LinearOrder V] [LinearOrder U]

theorem mem_v {X : Finset (Finset V)} (hX : IsComplex X) {v : V} : v ∈ verts X ↔ ∃ s ∈ X, v ∈ s := by
  unfold verts
  simp only [Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨fun h => h.1, fun ⟨s, hs, hv⟩ => ⟨⟨s, hs, hv⟩, hX.2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩⟩

theorem iso_of_injOn {X : Finset (Finset V)} (hX : IsComplex X) (f : V → U) (hf : Set.InjOn f (verts X : Set V)) {Y : Finset (Finset U)}
    (hY : ∀ F, F ∈ Y ↔ ∃ s ∈ X, F = s.image f) : IsComplex Y ∧ SimpIso X Y := by
  have hsub : ∀ s ∈ X, s ⊆ verts X := fun s hs v hv => (mem_v hX).2 ⟨s, hs, hv⟩
  have hc : IsComplex Y := by
    refine ⟨(hY _).2 ⟨∅, hX.1, by simp⟩, fun F hF G hG => ?_⟩
    obtain ⟨s, hs, rfl⟩ := (hY _).1 hF
    refine (hY _).2 ⟨s.filter fun v => f v ∈ G, hX.2 s hs _ (Finset.filter_subset _ _), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hG hx)
      exact ⟨v, ⟨hv, hx⟩, rfl⟩
    · rintro ⟨v, ⟨-, h⟩, rfl⟩; exact h
  have hv : ∀ v : verts X, f v.1 ∈ verts Y := fun v => by
    obtain ⟨s, hs, h⟩ := (mem_v hX).1 v.2
    exact (mem_v hc).2 ⟨_, (hY _).2 ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ h⟩
  let g : verts X → verts Y := fun v => ⟨f v.1, hv v⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact Subtype.ext (hf a.2 b.2 (congrArg Subtype.val hab))
    · rintro ⟨w, hw⟩
      obtain ⟨F, hF, hwF⟩ := (mem_v hc).1 hw
      obtain ⟨s, hs, rfl⟩ := (hY _).1 hF
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hwF
      exact ⟨⟨v, hsub s hs hv'⟩, rfl⟩
  refine ⟨hc, Equiv.ofBijective g hg, hsub, fun t ht x hx => (mem_v hc).2 ⟨t, ht, hx⟩, fun s => ?_⟩
  have key : (s.map (Equiv.ofBijective g hg).toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := by
    ext x
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.subtype_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  rw [key, hY]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨u, hu, hue⟩
    have h1 : s.map (Function.Embedding.subtype (· ∈ verts X)) = u := by
      refine Finset.coe_injective (hf.image_eq_image_iff ?_ ?_ |>.1 ?_)
      · intro x hx
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx); exact a.2
      · intro x hx; exact hsub u hu hx
      · rw [← Finset.coe_image, ← Finset.coe_image, hue]
    rw [h1]; exact hu

attribute [local instance] AtomOf.linearOrder

theorem mem_at {Y : Finset (Finset V)} {T : V → V} {s : Finset V} :
    s ∈ atoms Y T ↔ s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧ ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s := by
  unfold atoms; exact Finset.mem_filter

theorem mem_or {Y : Finset (Finset V)} {T : V → V} {A : Finset (AtomOf V)} :
    A ∈ orbitC Y T ↔ (∀ a ∈ A, a.val ∈ atoms Y T) ∧ A.biUnion AtomOf.val ∈ Y := by
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun _ => ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (h ha); exact hs
  · exact Finset.mem_map.2 ⟨a.val, h a ha, rfl⟩

theorem or_cx {Y : Finset (Finset V)} (hY : IsComplex Y) (T : V → V) : IsComplex (orbitC Y T) := by
  refine ⟨mem_or.2 ⟨by simp, by simpa using hY.1⟩, fun A hA A' hA' => ?_⟩
  obtain ⟨h1, h2⟩ := mem_or.1 hA
  exact mem_or.2 ⟨fun a ha => h1 a (hA' ha), hY.2 _ h2 _ (Finset.biUnion_subset_biUnion_of_subset_left _ hA')⟩

/-- **Transport.** Let `f` be one-to-one on the vertices of `X`, let the faces of `Y` be the images of the faces of `X`, and let `T' f = f T` on the vertices, `T` a map of the
vertices. Then the orbit complexes of `T` on `X` and of `T'` on `Y` are isomorphic. -/
theorem orb_trans {X : Finset (Finset V)} (hX : IsComplex X) (f : V → U) (hf : Set.InjOn f (verts X : Set V)) {Y : Finset (Finset U)}
    (hY₀ : ∀ F : Finset U, F ∈ Y ↔ ∃ s ∈ X, (F : Set U) = f '' (s : Set V)) {T : V → V} {T' : U → U} (hT : ∀ v ∈ verts X, T v ∈ verts X) (hc : ∀ v ∈ verts X, T' (f v) = f (T v)) :
    IsComplex (orbitC Y T') ∧ SimpIso (orbitC X T) (orbitC Y T') := by
  have hY : ∀ F, F ∈ Y ↔ ∃ s ∈ X, F = s.image f := fun F => (hY₀ F).trans (exists_congr fun s => and_congr_right fun _ => by
    rw [← Finset.coe_image, Finset.coe_inj])
  have hsub : ∀ s ∈ X, s ⊆ verts X := fun s hs v hv => (mem_v hX).2 ⟨s, hs, hv⟩
  have inj : ∀ s ⊆ verts X, ∀ t ⊆ verts X, s.image f = t.image f → s = t := fun s hs t ht h =>
    Finset.coe_injective ((hf.image_eq_image_iff (by exact_mod_cast hs) (by exact_mod_cast ht)).1 (by rw [← Finset.coe_image, ← Finset.coe_image, h]))
  have hmem : ∀ s ⊆ verts X, (s.image f ∈ Y ↔ s ∈ X) := fun s hs =>
    ⟨fun h => by obtain ⟨t, ht, e⟩ := (hY _).1 h; rw [inj s hs t (hsub t ht) e]; exact ht, fun h => (hY _).2 ⟨s, h, rfl⟩⟩
  have hinv : ∀ s ⊆ verts X, ((s.image f).image T' = s.image f ↔ s.image T = s) := fun s hs => by
    have h1 : (s.image f).image T' = (s.image T).image f := by
      rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun v hv => hc v (hs hv)
    rw [h1]
    refine ⟨inj _ (fun x hx => ?_) _ hs, fun h => by rw [h]⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx; exact hT v (hs hv)
  have hat : ∀ a, a ∈ atoms Y T' ↔ ∃ s ∈ atoms X T, a = s.image f := by
    intro a
    constructor
    · intro ha
      obtain ⟨h1, h2, h3, h4⟩ := mem_at.1 ha
      obtain ⟨s, hs, rfl⟩ := (hY _).1 h1
      refine ⟨s, mem_at.2 ⟨hs, Finset.image_nonempty.1 h2, (hinv s (hsub s hs)).1 h3, fun t ht hts htn hti => ?_⟩, rfl⟩
      exact inj t (hsub t ht) s (hsub s hs) (h4 _ ((hY _).2 ⟨t, ht, rfl⟩) (Finset.image_subset_image hts) (htn.image _) ((hinv t (hsub t ht)).2 hti))
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := mem_at.1 hs
      refine mem_at.2 ⟨(hY _).2 ⟨s, h1, rfl⟩, h2.image _, (hinv s (hsub s h1)).2 h3, fun t ht hts htn hti => ?_⟩
      obtain ⟨r, hr, rfl⟩ := (hY _).1 ht
      have hrs : r ⊆ s := fun x hx => by
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (hts (Finset.mem_image_of_mem f hx))
        rwa [← hf (hsub s h1 hy) (hsub r hr hx) e]
      rw [h4 r hr hrs (Finset.image_nonempty.1 htn) ((hinv r (hsub r hr)).1 hti)]
  have hOX := or_cx hX T
  have hva : ∀ a ∈ verts (orbitC X T), a.val ∈ atoms X T := fun a ha => by
    obtain ⟨A, hA, h⟩ := (mem_v hOX).1 ha; exact (mem_or.1 hA).1 a h
  have hav : ∀ {s}, s ∈ atoms X T → s ⊆ verts X := fun hs => hsub _ (mem_at.1 hs).1
  refine iso_of_injOn hOX (fun a => (⟨a.val.image f⟩ : AtomOf U)) (fun a ha b hb h => ?_) (fun F => ?_)
  · have h1 := inj _ (hav (hva a ha)) _ (hav (hva b hb)) (AtomOf.mk.inj h)
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; exact congrArg _ h1
  · have hun : ∀ A : Finset (AtomOf V), (A.image fun a => (⟨a.val.image f⟩ : AtomOf U)).biUnion AtomOf.val = (A.biUnion AtomOf.val).image f := fun A => by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨v, ⟨a, ha, hv⟩, rfl⟩
      · rintro ⟨v, ⟨a, ha, hv⟩, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, Finset.mem_image_of_mem _ hv⟩
    have hus : ∀ A : Finset (AtomOf V), (∀ a ∈ A, a.val ∈ atoms X T) → A.biUnion AtomOf.val ⊆ verts X := fun A hA x hx => by
      obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hx; exact hav (hA a ha) h
    constructor
    · intro hF
      obtain ⟨h1, h2⟩ := mem_or.1 hF
      let A : Finset (AtomOf V) := ((atoms X T).map (AtomOf.emb V)).filter fun a => (⟨a.val.image f⟩ : AtomOf U) ∈ F
      have hA1 : ∀ a ∈ A, a.val ∈ atoms X T := fun a ha => by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (Finset.mem_filter.1 ha).1; exact hs
      have hA : F = A.image fun a => (⟨a.val.image f⟩ : AtomOf U) := by
        ext x
        rw [Finset.mem_image]
        constructor
        · intro hx
          obtain ⟨s, hs, e⟩ := (hat _).1 (h1 x hx)
          have e' : (⟨s.image f⟩ : AtomOf U) = x := by obtain ⟨x⟩ := x; exact congrArg _ e.symm
          exact ⟨⟨s⟩, Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨s, hs, rfl⟩, by dsimp only; rw [e']; exact hx⟩, e'⟩
        · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
      refine ⟨A, mem_or.2 ⟨hA1, ?_⟩, hA⟩
      rw [hA, hun] at h2
      exact (hmem _ (hus A hA1)).1 h2
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨h1, h2⟩ := mem_or.1 hA
      refine mem_or.2 ⟨fun a ha => ?_, by rw [hun]; exact (hY _).2 ⟨_, h2, rfl⟩⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact (hat _).2 ⟨_, h1 b hb, rfl⟩

theorem PSD_iso {X : Finset (Finset V)} {Y : Finset (Finset U)} (hX : IsComplex X) (hY : IsComplex Y) (h : SimpIso X Y) {d : ℕ} (hd : PSD X d) : PSD Y d :=
  ⟨ODDLEM.pure_iso h hd.1, HXP3FLAT.shell_iso hY h hd.2.1, by rw [← FUSSLINK.iso_dim hX hY h]; exact hd.2.2⟩

theorem shell_pure {K : Finset (Finset V)} (h : SHL.Shellable K) : IsPure K := by
  obtain ⟨N, Fc, -, h2, h3, -⟩ := h
  intro s hs
  obtain ⟨h4, h5⟩ := F1.Glue.mem_facets_iff.1 hs
  obtain ⟨i, hi, h6⟩ := (h2 s).1 h4
  rw [h5 _ ((h2 _).2 ⟨i, hi, subset_rfl⟩) h6, h3 i hi]; ring

end Tr

end A3EASY

namespace A3EASY

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Dict
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem rotL_neg (B : Type) (a : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : ROTCM.rotL B (-a) (ROTCM.rotL B a z) = z := by
  have h := congrArg (fun f => f z) (REM3.rotL_comp B (-a) a)
  rw [neg_add_cancel, REM3.rotL_zero] at h; exact h

theorem rotL_inj (B : Type) (a : ℝ) : Function.Injective (ROTCM.rotL B a) := Function.LeftInverse.injective (rotL_neg B a)

theorem rotL_turn (B : Type) (a : ℝ) (n : ℕ) (y : B →₀ ℝ) : ROTCM.rotL B (a - n * Real.pi) (y, 0) = ROTCM.rotL B a (((-1 : ℝ) ^ n) • y, 0) := by
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi]
  dsimp only
  rw [smul_smul, smul_smul, mul_comm (Real.cos a), mul_comm (Real.sin a), smul_zero, smul_zero, sub_zero, add_zero, smul_zero, smul_zero, sub_zero, add_zero]

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B} (hst : IsStar χ st)

omit [Finite W] in
theorem ray_eq (v : FussVtx B) : ray χ m false v =
    ROTCM.rotL B (Real.pi * ((m : ℝ) * (P1OF.pos χ m (v.root, v.colour) : ℝ)) / ((m : ℝ) * χ.order + 2)) (eps χ m (v.root, v.colour) • v.pt, 0) := by
  have e : eps χ m (v.root, v.colour) = (-1 : ℝ) ^ turns χ m v := by unfold eps turns; dsimp only; split_ifs <;> rfl
  rw [e, ← rotL_turn]
  unfold ray phase
  congr 2
  have : (m : ℝ) * χ.order + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  simp

omit [DecidableEq B] in
theorem rv_inj_aux {Φ : FussVtx B → Vt B} (hb : Set.BijOn Φ (verts (cpfL cs χ m) : Set (FussVtx B)) (Vtx χ st m))
    (hr : ∀ v ∈ verts (cpfL cs χ m), rv χ m false (Φ v) = ray χ m false v)
    (hi : ∀ v ∈ verts (cpfL cs χ m), ∀ v' ∈ verts (cpfL cs χ m), ray χ m false v = ray χ m false v' → v = v') :
    ∀ x ∈ Vtx χ st m, ∀ y ∈ Vtx χ st m, rv χ m false x = rv χ m false y → x = y := by
  intro x hx y hy h
  obtain ⟨v, hv, rfl⟩ := hb.surjOn hx
  obtain ⟨v', hv', rfl⟩ := hb.surjOn hy
  rw [hr v hv, hr v' hv'] at h
  rw [hi v hv v' hv' h]

include hM hm hst in
theorem dict_ex : ∃ Φ, Dict χ st m Φ := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨h13, h14, -, -, -, -, -, -, h19, -, -⟩ := (unitProof_VIII11M cs hM χ m hm).2 st hst
  obtain ⟨⟨p, hp, -⟩, -⟩ := h13
  obtain ⟨-, -, -, hB, -⟩ := h14
  obtain ⟨b1, b2, b3⟩ := hB p fun a ha => (hp a ha).1
  obtain ⟨c0, ⟨cR, -⟩, ⟨cS, -⟩, ⟨cS2, -⟩, cW, cRel, c2, -⟩ := h19
  obtain ⟨r1, r2, -, r4, -⟩ := unitProof_FUSSRAY B W M cs hM χ m hm1
  set Φ := Th χ st m p with hΦ
  have hr : ∀ v ∈ verts (cpfL cs χ m), rv χ m false (Φ v) = ray χ m false v := fun v hv => by rw [(b3 v hv).1, ray_eq]
  have hi : ∀ v ∈ verts (cpfL cs χ m), ∀ v' ∈ verts (cpfL cs χ m), ray χ m false v = ray χ m false v' → v = v' := fun v hv v' hv' h =>
    ((r2 v hv false).2 v' hv' false 1 one_pos (by rw [one_smul]; exact h)).2
  have inj := rv_inj_aux χ b1 hr hi
  have hR : ∀ v ∈ verts (cpfL cs χ m), fuR χ m v ∈ verts (cpfL cs χ m) := fun v hv => (r1 v hv).2.1
  have hS : ∀ v ∈ verts (cpfL cs χ m), fuS χ m v ∈ verts (cpfL cs χ m) := fun v hv => (r1 v hv).2.2.1
  have hRk : ∀ k, ∀ v ∈ verts (cpfL cs χ m), (fuR χ m)^[k] v ∈ verts (cpfL cs χ m) := fun k => by
    induction k with
    | zero => exact fun v hv => hv
    | succ k ih => intro v hv; rw [Function.iterate_succ_apply']; exact hR _ (ih v hv)
  have rot : ∀ v ∈ verts (cpfL cs χ m), Rm χ st (Φ (fuR χ m v)) = Φ v := fun v hv => by
    have h1 := b1.mapsTo (Finset.mem_coe.2 (hR v hv))
    refine inj _ (cR.mapsTo h1) _ (b1.mapsTo (Finset.mem_coe.2 hv)) ?_
    rw [← (c2 _ h1).2.1, ← (c2 _ h1).1, hr _ (hR v hv), hr v hv]
    have h2 := (r1 v hv).2.2.2.2.1
    have h3 := (r1 _ (hR v hv)).2.2.2.1
    rw [← h3] at h2
    exact h2
  have s1 : ∀ v ∈ verts (cpfL cs χ m), S1 (Φ v) = Φ ((fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v)) := fun v hv => by
    have h1 := b1.mapsTo (Finset.mem_coe.2 hv)
    have h2 := hRk (m * χ.order + 2 - m) _ (hS v hv)
    refine inj _ (cS.mapsTo h1) _ (b1.mapsTo (Finset.mem_coe.2 h2)) ?_
    rw [← (c2 _ h1).2.2.1, hr _ h2, hr v hv, ← (r1 v hv).2.2.2.2.2.1]
    exact Prod.ext rfl rfl
  refine ⟨Φ, b1, fun F => ⟨?_, ?_⟩, ?_, rot, s1, ?_⟩
  · rintro ⟨A, hA, hF⟩
    obtain ⟨f, hf, rfl⟩ := (b2 A).1 hA
    classical
    refine ⟨f.filter fun v => Φ v ∈ F, (FUSSRAY.cpf_cx ⟨B, M, W, cs, P1MKB.swapC χ, hM⟩ rfl hm1).2 f hf.1 _ (Finset.filter_subset _ _), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := hF hx
      exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hv, hx⟩), rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨f', hf', hs, hc⟩ := FUSSFAN.pure' ⟨B, M, W, cs, P1MKB.swapC χ, hM⟩ (χ := χ) rfl hm1 _ hf
    exact ⟨_, (b2 _).2 ⟨f', (fct_card hM χ hm1).2 ⟨hf', hc⟩, rfl⟩, Set.image_mono (Finset.coe_subset.2 hs)⟩
  · intro w v hv
    change cl χ st m _ _ = Wa cs w (cl χ st m _ _)
    rw [(c0 _ _).2.2.2 w, map_smul]; rfl
  · intro v hv
    have h1 := b1.mapsTo (Finset.mem_coe.2 hv)
    have h2 := hRk (m * χ.order + 2 - m) _ (hS v hv)
    refine cR.injOn (cS2.mapsTo h1) (b1.mapsTo (Finset.mem_coe.2 (hRk _ _ (hS v hv)))) ?_
    rw [(cRel _ h1).2.1, Function.iterate_succ_apply', rot _ h2, s1 v hv]

end Dict

end A3EASY

namespace A3EASY

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section ShellQ
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem shellQ (Q : F18.CoxFactor) {m : ℕ} (hm : 1 ≤ m) : IsComplex (FUSS.cpfM Q.cs Q.chi m) ∧ ∀ w : Q.G, SHL.Shellable (orbitC (FUSS.cpfM Q.cs Q.chi m) (fuAct Q.cs w)) :=
  ⟨HXJOINFL.cpfM_complex Q m hm, fun w => (((JOINFL.unitProof_JOINFL.2.2 Q).1 m hm).2 w).2.2.2.2.1⟩

end ShellQ

/-- a free homology group of rank `r` goes to an isomorphic complex -/
theorem hom_tr {V U : Type} [LinearOrder V] [LinearOrder U] {X : Finset (Finset V)} {Y : Finset (Finset U)} (h : SimpIso X Y) (i : ℤ) (r : ℕ)
    (hX : Module.Free ℤ (homology X i) ∧ Module.Finite ℤ (homology X i) ∧ Module.finrank ℤ (homology X i) = r) :
    Module.Free ℤ (homology Y i) ∧ Module.Finite ℤ (homology Y i) ∧ Module.finrank ℤ (homology Y i) = r := by
  obtain ⟨e⟩ := (F16.Glue.simpIso_homIso X Y h).2 i
  obtain ⟨h1, h2, h3⟩ := hX
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e, e.finrank_eq.symm.trans h3⟩

theorem hom_sub {V U : Type} [LinearOrder V] [LinearOrder U] {X : Finset (Finset V)} {Y : Finset (Finset U)} (h : SimpIso X Y) (i : ℤ)
    (hX : Subsingleton (homology X i)) : Subsingleton (homology Y i) := by
  obtain ⟨e⟩ := (F16.Glue.simpIso_homIso X Y h).2 i
  exact e.symm.toEquiv.subsingleton

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B} (hst : IsStar χ st)

local notation "XX" => cpfL cs χ m

include hM hm

theorem X_cx : IsComplex XX := FUSSRAY.cpf_cx ⟨B, M, W, cs, P1MKB.swapC χ, hM⟩ rfl (by omega)

theorem R_v {v : FussVtx B} (hv : v ∈ verts XX) : fuR χ m v ∈ verts XX := ((unitProof_FUSSRAY B W M cs hM χ m (by omega)).1 v hv).2.1
theorem S_v {v : FussVtx B} (hv : v ∈ verts XX) : fuS χ m v ∈ verts XX := ((unitProof_FUSSRAY B W M cs hM χ m (by omega)).1 v hv).2.2.1
theorem W_v (w : W) {v : FussVtx B} (hv : v ∈ verts XX) : fuAct cs w v ∈ verts XX := (((unitProof_FUSSRAY B W M cs hM χ m (by omega)).1 v hv).1 w).1
theorem Rk_v (k : ℕ) {v : FussVtx B} (hv : v ∈ verts XX) : (fuR χ m)^[k] v ∈ verts XX := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact R_v hM χ hm ih

theorem grp4 {v : FussVtx B} (hv : v ∈ verts XX) : (fuR χ m)^[m * χ.order + 2] v = v ∧ fuS χ m (fuS χ m v) = v ∧ fuR χ m (fuS χ m (fuR χ m v)) = fuS χ m v := by
  obtain ⟨h1, -, h2, h3⟩ := (unitProof_FUSSRAY B W M cs hM χ m (by omega)).2.2.2.1 v hv
  refine ⟨h1, h2, ?_⟩
  have h4 := ((unitProof_FUSSRAY B W M cs hM χ m (by omega)).2.2.2.1 _ (R_v hM χ hm (S_v hM χ hm (R_v hM χ hm hv)))).2.2.1
  rw [h3] at h4; exact h4.symm

/-- `R^k S R^k = S` -/
theorem dih (k : ℕ) {v : FussVtx B} (hv : v ∈ verts XX) : (fuR χ m)^[k] (fuS χ m ((fuR χ m)^[k] v)) = fuS χ m v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply (fuR χ m) k (fuS χ m _), Function.iterate_succ_apply', (grp4 hM χ hm (Rk_v hM χ hm k hv)).2.2, ih]

/-- the maps `S`, `R^k` commute with `w` on the vertices: carried by the dictionary -/
theorem comm_of {Φ : FussVtx B → Vt B} (hD : Dict χ st m Φ) (hst : IsStar χ st) (w : W) {v : FussVtx B} (hv : v ∈ verts XX) (k : ℕ) :
    (fuR χ m)^[k] (fuAct cs w v) = fuAct cs w ((fuR χ m)^[k] v) := by
  have h19 := ((unitProof_VIII11M cs hM χ m hm).2 st hst).2.2.2.2.2.2.2.2.1
  obtain ⟨-, ⟨cR, -⟩, -, -, cW, -⟩ := h19
  have one : ∀ v ∈ verts XX, fuR χ m (fuAct cs w v) = fuAct cs w (fuR χ m v) := fun v hv => by
    have a1 := R_v hM χ hm (W_v hM χ hm w hv)
    have a2 := W_v hM χ hm w (R_v hM χ hm hv)
    refine hD.bij.injOn (Finset.mem_coe.2 a1) (Finset.mem_coe.2 a2) (cR.injOn (hD.bij.mapsTo (Finset.mem_coe.2 a1)) (hD.bij.mapsTo (Finset.mem_coe.2 a2)) ?_)
    rw [hD.rot _ (W_v hM χ hm w hv), hD.act w _ (R_v hM χ hm hv), (cW w _ (hD.bij.mapsTo (Finset.mem_coe.2 (R_v hM χ hm hv)))).1, hD.rot v hv, hD.act w v hv]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, one _ (Rk_v hM χ hm k hv)]

/-- `R` maps faces to faces -/
theorem R_face {Φ : FussVtx B → Vt B} (hD : Dict χ st m Φ) (hst : IsStar χ st) (k : ℕ) {s : Finset (FussVtx B)} (hs : s ∈ XX) : s.image (fuR χ m)^[k] ∈ XX := by
  have h19 := ((unitProof_VIII11M cs hM χ m hm).2 st hst).2.2.2.2.2.2.2.2.1
  obtain ⟨-, ⟨cR, -⟩, -⟩ := h19
  have hsub : ∀ s ∈ XX, ∀ v ∈ s, v ∈ verts XX := fun s hs v hv => (mem_v (X_cx hM χ hm)).2 ⟨s, hs, hv⟩
  have one : ∀ s ∈ XX, s.image (fuR χ m) ∈ XX := fun s hs => by
    obtain ⟨A, hA, hAs⟩ := (hD.face (Φ '' (s : Set (FussVtx B)))).2 ⟨s, hs, rfl⟩
    have h2 : ∃ A ∈ Fcs χ st m, Φ '' ((s.image (fuR χ m) : Finset (FussVtx B)) : Set (FussVtx B)) ⊆ A := by
      refine ⟨_, fcs_Ri hM χ (by omega) hst hA, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      refine ⟨Φ u, hAs ⟨u, hu, rfl⟩, ?_⟩
      rw [← hD.rot u (hsub s hs u hu)]
      exact Ri_R hM χ hst (hD.bij.mapsTo (Finset.mem_coe.2 (R_v hM χ hm (hsub s hs u hu))))
    obtain ⟨f, hf, e⟩ := (hD.face _).1 h2
    have h3 : s.image (fuR χ m) = f := by
      refine Finset.coe_injective ((hD.bij.injOn.image_eq_image_iff ?_ ?_).1 e)
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
        exact Finset.mem_coe.2 (R_v hM χ hm (hsub s hs u hu))
      · intro v hv; exact Finset.mem_coe.2 (hsub f hf v hv)
    rw [h3]; exact hf
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have := one _ ih
    rwa [Finset.image_image, ← Function.iterate_succ'] at this

theorem R_onto {Φ : FussVtx B → Vt B} (hD : Dict χ st m Φ) (hst : IsStar χ st) (k : ℕ) {s : Finset (FussVtx B)} (hs : s ∈ XX) :
    ∃ s' ∈ XX, s'.image (fuR χ m)^[k] = s := by
  have hsub : ∀ v ∈ s, v ∈ verts XX := fun v hv => (mem_v (X_cx hM χ hm)).2 ⟨s, hs, hv⟩
  have per : ∀ q, ∀ v ∈ verts XX, (fuR χ m)^[(m * χ.order + 2) * q] v = v := fun q v hv => by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, (grp4 hM χ hm hv).1, ih]
  refine ⟨_, R_face hM χ hm hD hst ((m * χ.order + 2) * k - k) hs, ?_⟩
  rw [Finset.image_image, ← Function.iterate_add]
  have e : k + ((m * χ.order + 2) * k - k) = (m * χ.order + 2) * k := by
    have : k ≤ (m * χ.order + 2) * k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [e]
  exact (Finset.image_congr fun v hv => per k v (hsub v hv)).trans Finset.image_id

theorem Rk_inj (k : ℕ) {v v' : FussVtx B} (hv : v ∈ verts XX) (hv' : v' ∈ verts XX) (h : (fuR χ m)^[k] v = (fuR χ m)^[k] v') : v = v' := by
  have h2 := dih hM χ hm k hv
  rw [h, dih hM χ hm k hv'] at h2
  rw [← (grp4 hM χ hm hv).2.1, ← h2, (grp4 hM χ hm hv').2.1]

/-- faces of `K` through `Φ ∘ R^k` -/
theorem K_face {Φ : FussVtx B → Vt B} (hD : Dict χ st m Φ) (hst : IsStar χ st) [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) (k : ℕ)
    (F : Finset (Vt B)) : F ∈ K ↔ ∃ s ∈ XX, (F : Set (Vt B)) = (fun v => Φ ((fuR χ m)^[k] v)) '' (s : Set (FussVtx B)) := by
  rw [hK, hD.face]
  constructor
  · rintro ⟨f, hf, e⟩
    obtain ⟨s, hs, rfl⟩ := R_onto hM χ hm hD hst k hf
    refine ⟨s, hs, ?_⟩
    rw [e, Finset.coe_image, Set.image_image]
  · rintro ⟨s, hs, e⟩
    exact ⟨_, R_face hM χ hm hD hst k hs, by rw [e, Finset.coe_image, Set.image_image]⟩

omit hM hm [DecidableEq B] in
/-- the complex `K` exists -/
theorem K_ex {Φ : FussVtx B → Vt B} (hD : Dict χ st m Φ) : ∃ K : Finset (Finset (Vt B)), IsCPF χ st m K := by
  classical
  refine ⟨(cpfL cs χ m).image fun s => s.image Φ, fun F => ?_⟩
  rw [hD.face, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, Finset.coe_image⟩
  · rintro ⟨s, hs, e⟩; exact ⟨s, hs, Finset.coe_injective (by rw [e, Finset.coe_image])⟩

omit hM hm [DecidableEq B] in
open Classical in
theorem KG_none (G : FussVtx B → FussVtx B) (w : W) : KG cs χ m G ∅ w = orbitC XX fun v => G (fuAct cs w v) := by
  have h : cpfmY cs χ m ∅ = XX := by
    unfold cpfmY
    exact Finset.filter_true_of_mem fun t _ v _ r hr => absurd hr (Set.notMem_empty r)
  unfold KG; rw [h]

omit [Fintype B] [DecidableEq B] [Finite W] hM hm in
theorem eigY_none (w : W) : eigY cs ∅ 1 w = fixP cs w ∧ eigY cs ∅ (-1) w = fixN cs w := by
  have h : flat M (∅ : Set (B →₀ ℝ)) = ⊤ := eq_top_iff.2 fun v _ r hr => absurd hr (Set.notMem_empty r)
  unfold eigY fixP fixN
  rw [h, top_inf_eq, top_inf_eq, one_smul]
  refine ⟨rfl, ?_⟩
  ext v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [neg_one_smul, ← neg_eq_zero, neg_sub, sub_neg_eq_add, add_comm]

/-- the conjugation, for one dictionary -/
theorem conj {Φ : FussVtx B → Vt B} (hD : Dict χ st m Φ) (he : Even m) {v : FussVtx B} (hv : v ∈ verts XX) :
    S1 (Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2] v)) = Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2] (fuS χ m v)) ∧
    S2 χ st (Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2 + 1] v)) = Φ ((fuR χ m)^[(m * χ.order + 2 - m) / 2 + 1] (fuT χ m v)) := by
  set c := (m * χ.order + 2 - m) / 2 with hc
  have e : m * χ.order + 2 - m = c + c := by
    obtain ⟨q, hq⟩ := he
    have : m * χ.order + 2 - m = 2 * (q * χ.order + 1 - q) := by rw [hq, add_mul]; omega
    omega
  constructor
  · rw [hD.s1 _ (Rk_v hM χ hm c hv), e, Function.iterate_add_apply, dih hM χ hm c hv]
  · rw [hD.s2 _ (Rk_v hM χ hm (c + 1) hv), e, add_assoc, Function.iterate_add_apply, dih hM χ hm (c + 1) hv, Function.iterate_succ_apply]
    unfold fuT
    rw [(grp4 hM χ hm hv).2.2]

include hst

theorem d2_iso [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) (he : Even m) (w : W) :
    IsComplex (orbitC K fun v => S1 (Wa cs w v)) ∧ SimpIso (KG cs χ m (fuS χ m) ∅ w) (orbitC K fun v => S1 (Wa cs w v)) ∧
    IsComplex (orbitC K fun v => S2 χ st (Wa cs w v)) ∧ SimpIso (KG cs χ m (fuT χ m) ∅ w) (orbitC K fun v => S2 χ st (Wa cs w v)) := by
  obtain ⟨Φ, hD⟩ := dict_ex hM χ hm hst
  have hf : ∀ k, Set.InjOn (fun v => Φ ((fuR χ m)^[k] v)) (verts XX : Set (FussVtx B)) := fun k v hv v' hv' h =>
    Rk_inj hM χ hm k hv hv' (hD.bij.injOn (Finset.mem_coe.2 (Rk_v hM χ hm k hv)) (Finset.mem_coe.2 (Rk_v hM χ hm k hv')) h)
  have a1 := orb_trans (X_cx hM χ hm) _ (hf ((m * χ.order + 2 - m) / 2)) (K_face hM χ hm hD hst hK _) (T := fun v => fuS χ m (fuAct cs w v)) (T' := fun v => S1 (Wa cs w v))
    (fun v hv => S_v hM χ hm (W_v hM χ hm w hv)) fun v hv => by
      rw [← hD.act w _ (Rk_v hM χ hm _ hv), ← comm_of hM χ hm hD hst w hv, (conj hM χ hm hD he (W_v hM χ hm w hv)).1]
  have a2 := orb_trans (X_cx hM χ hm) _ (hf ((m * χ.order + 2 - m) / 2 + 1)) (K_face hM χ hm hD hst hK _) (T := fun v => fuT χ m (fuAct cs w v)) (T' := fun v => S2 χ st (Wa cs w v))
    (fun v hv => S_v hM χ hm (R_v hM χ hm (W_v hM χ hm w hv))) fun v hv => by
      rw [← hD.act w _ (Rk_v hM χ hm _ hv), ← comm_of hM χ hm hD hst w hv, (conj hM χ hm hD he (W_v hM χ hm w hv)).2]
  rw [KG_none, KG_none]
  exact ⟨a1.1, a1.2, a2.1, a2.2⟩

theorem d2 [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) (he : Even m) (w : W) :
    PSD (orbitC K fun v => S1 (Wa cs w v)) (Module.finrank ℝ (fixP cs w)) ∧ PSD (orbitC K fun v => S2 χ st (Wa cs w v)) (Module.finrank ℝ (fixN cs w)) := by
  obtain ⟨b1, b2, b3, b4⟩ := d2_iso hM χ hm hst hK he w
  have h1 := unitProof_R3EVEN.1 B W M cs hM χ m (by omega) he ∅ (Set.empty_subset _) w fun v _ r hr => absurd hr (Set.notMem_empty r)
  have h2 := unitProof_R3EVEN.2 B W M cs hM χ m (by omega) he ∅ (Set.empty_subset _) w fun v _ r hr => absurd hr (Set.notMem_empty r)
  rw [(eigY_none w).1] at h1
  rw [(eigY_none w).2] at h2
  exact ⟨PSD_iso h1.1 b1 b2 ⟨shell_pure h1.2.1, h1.2.1, by linarith [h1.2.2.1]⟩, PSD_iso h2.1 b3 b4 ⟨shell_pure h2.2.1, h2.2.1, by linarith [h2.2.2.1]⟩⟩

theorem shell0 (w : W) : SHL.Shellable (orbitC XX (fuAct cs w)) := by
  obtain ⟨hX, h1⟩ := shellQ (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (m := m) (by omega)
  replace h1 := h1 w
  have e : XX = (FUSS.cpfM cs (P1MKB.swapC χ) m).image fun s => s.image FUSSFAN.mir := FUSSFAN.cpfL_eq cs hM χ (by omega)
  have hf : ∀ F : Finset (FussVtx B), F ∈ XX ↔ ∃ s ∈ FUSS.cpfM cs (P1MKB.swapC χ) m, (F : Set (FussVtx B)) = FUSSFAN.mir '' (s : Set (FussVtx B)) := fun F => by
    rw [e, Finset.mem_image]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [← Finset.coe_image, Finset.coe_inj, eq_comm]
  have hv : ∀ v, FUSSFAN.mir v ∈ verts XX → v ∈ verts (FUSS.cpfM cs (P1MKB.swapC χ) m) := fun v h => by
    obtain ⟨F, hF, hvF⟩ := (mem_v (X_cx hM χ hm)).1 h
    obtain ⟨s, hs, e⟩ := (hf F).1 hF
    have : FUSSFAN.mir v ∈ (F : Set (FussVtx B)) := hvF
    rw [e] at this
    obtain ⟨u, hu, hu'⟩ := this
    exact (mem_v hX).2 ⟨s, hs, FUSSFAN.mir_inj hu' ▸ hu⟩
  have hv' : ∀ v ∈ verts (FUSS.cpfM cs (P1MKB.swapC χ) m), FUSSFAN.mir v ∈ verts XX := fun v h => by
    obtain ⟨s, hs, hvs⟩ := (mem_v hX).1 h
    refine (mem_v (X_cx hM χ hm)).2 ⟨s.image FUSSFAN.mir, (hf _).2 ⟨s, hs, Finset.coe_image⟩, Finset.mem_image_of_mem _ hvs⟩
  obtain ⟨-, hi⟩ := orb_trans hX FUSSFAN.mir FUSSFAN.mir_inj.injOn hf (T := fuAct cs w) (T' := fuAct cs w)
    (fun v h => hv _ (by rw [← FUSSFAN.mir_W cs]; exact W_v hM χ hm w (hv' v h))) fun v _ => FUSSFAN.mir_W cs w v
  have hc : IsComplex (orbitC XX (fuAct cs w)) := or_cx (X_cx hM χ hm) _
  have h2 : SHL.Shellable (orbitC (FUSS.cpfM cs (P1MKB.swapC χ) m) (fuAct cs w)) := h1
  exact HXP3FLAT.shell_iso hc hi h2

/-- the rotations at level `m ≥ 2`: pure, Cohen-Macaulay, of dimension `s - 1`, shellable for `s ≤ 2` -/
theorem q5 [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) (k : ℕ) (w : W) :
    let O := orbitC K fun v => (Rm χ st)^[k] (Wa cs w v)
    let s := mlt cs w (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)))
    IsPure O ∧ IsCM O ∧ dim O = (s : ℤ) - 1 ∧ (k = 0 ∨ s ≤ 2 → SHL.Shellable O) ∧
      (Module.Free ℤ (homology O ((s : ℤ) - 1)) ∧ Module.Finite ℤ (homology O ((s : ℤ) - 1)) ∧ Module.finrank ℤ (homology O ((s : ℤ) - 1)) = (m * χ.order + 1) ^ s) ∧
      ∀ i : ℤ, i ≠ (s : ℤ) - 1 → Subsingleton (homology O i) := by
  intro O s
  obtain ⟨Φ, hD⟩ := dict_ex hM χ hm hst
  have h19 := ((unitProof_VIII11M cs hM χ m hm).2 st hst).2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, ⟨cS, -⟩, -, cW, cRel, -⟩ := h19
  have mV : ∀ {v}, v ∈ verts XX → Φ v ∈ Vtx χ st m := fun hv => hD.bij.mapsTo (Finset.mem_coe.2 hv)
  have hstep : ∀ v ∈ verts XX, Rm χ st (S1 (Φ v)) = S1 (Φ (fuR χ m v)) := fun v hv => by
    have h1 := mV (R_v hM χ hm hv)
    have h2 := (cRel _ (cS.mapsTo h1)).2.2.1
    rw [(cRel _ h1).1, hD.rot v hv] at h2; exact h2
  have hstepk : ∀ k, ∀ v ∈ verts XX, (Rm χ st)^[k] (S1 (Φ v)) = S1 (Φ ((fuR χ m)^[k] v)) := fun k => by
    induction k with
    | zero => exact fun v hv => rfl
    | succ k ih => intro v hv; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v hv, hstep _ (Rk_v hM χ hm k hv)]
  have hface : ∀ F : Finset (Vt B), F ∈ K ↔ ∃ s ∈ XX, (F : Set (Vt B)) = (fun v => S1 (Φ v)) '' (s : Set (FussVtx B)) := by
    intro F
    constructor
    · intro hF
      obtain ⟨A, hA, hFA⟩ := (hK F).1 hF
      obtain ⟨f, hf, e⟩ := (hD.face (S1 '' (F : Set (Vt B)))).1 ⟨_, fcs_S1 hM χ (by omega) hst hA, Set.image_mono hFA⟩
      refine ⟨f, hf, ?_⟩
      have hFV : (F : Set (Vt B)) ⊆ Vtx χ st m := fun x hx => by
        obtain ⟨f', hf', e'⟩ := (hD.face (F : Set (Vt B))).1 ⟨A, hA, hFA⟩
        rw [e'] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        exact mV ((mem_v (X_cx hM χ hm)).2 ⟨f', hf', hv⟩)
      rw [← Set.image_image S1 Φ, ← e, Set.image_image]
      ext x
      constructor
      · intro hx; exact ⟨x, hx, (cRel x (hFV hx)).1⟩
      · rintro ⟨y, hy, rfl⟩; dsimp only; rw [(cRel y (hFV hy)).1]; exact hy
    · rintro ⟨f, hf, e⟩
      obtain ⟨A, hA, hfA⟩ := (hD.face _).2 ⟨f, hf, rfl⟩
      refine (hK _).2 ⟨_, fcs_S1 hM χ (by omega) hst hA, ?_⟩
      rw [e, ← Set.image_image S1 Φ]
      exact Set.image_mono hfA
  obtain ⟨hO, hi⟩ := orb_trans (X_cx hM χ hm) (fun v => S1 (Φ v)) (fun v hv v' hv' h => hD.bij.injOn hv hv' (cS.injOn (mV hv) (mV hv') h)) hface
    (T := rotT χ m (k, w)) (T' := fun v => (Rm χ st)^[k] (Wa cs w v)) (fun v hv => Rk_v hM χ hm k (W_v hM χ hm w hv)) fun v hv => by
      rw [← (cW w _ (mV hv)).2.1, ← hD.act w v hv, hstepk k _ (W_v hM χ hm w hv)]; rfl
  have h0 := (ROTLEV.unitProof_ROTLEV.2.1 B W M cs hM χ m hm k w).1
  rw [ROTCM.orbitS_singleton] at h0
  obtain ⟨⟨c1, c2, c3⟩, -, ⟨f1, f2, f3⟩, f4⟩ := h0
  have d1 : dim O = (s : ℤ) - 1 := by rw [← FUSSLINK.iso_dim c2.1 hO hi]; exact c3
  have hcm : IsCM O := by
    obtain ⟨e, he⟩ := (F16.Glue.simpIso_iff_F11 _ _).1 hi
    exact (F11.Iso.isCM_of_map _ _ e he).1 c2
  refine ⟨ODDLEM.pure_iso hi c1, hcm, d1, ?_, ?_, fun i hi' => ?_⟩
  rotate_left
  · exact hom_tr hi _ _ ⟨f1, f2, f3⟩
  · exact (hom_sub hi i) (f4 i hi')
  rintro (rfl | hs)
  · have h9 := shell0 hM χ hm hst w
    have h10 : orbitC XX (rotT χ m (0, w)) = orbitC XX (fuAct cs w) := rfl
    rw [h10] at hi
    exact HXP3FLAT.shell_iso hO hi h9
  refine UniA.unitProof_ROWDIM4.1 _ O hcm fun t ht => ?_
  have h5 : t.card ≤ O.sup Finset.card := Finset.le_sup (f := Finset.card) ht
  unfold dim at d1
  omega

end Main

end A3EASY

namespace A3EASY

open F1 F16 F18
open scoped TensorProduct

section Mult
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "TT" w => LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)

/-- complex conjugation on `V_ℂ` -/
noncomputable def cnj (B : Type) : ROTHOM.VC B →ₗ[ℝ] ROTHOM.VC B := LinearMap.rTensor (B →₀ ℝ) Complex.conjAe.toLinearMap

theorem cnj_t (c : ℂ) (v : B →₀ ℝ) : cnj B (c ⊗ₜ[ℝ] v) = (starRingEnd ℂ c) ⊗ₜ[ℝ] v := rfl

theorem cnj_cnj (x : ROTHOM.VC B) : cnj B (cnj B x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c v => rw [cnj_t, cnj_t, Complex.conj_conj]

theorem cnj_smul (z : ℂ) (x : ROTHOM.VC B) : cnj B (z • x) = (starRingEnd ℂ z) • cnj B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul c v => rw [TensorProduct.smul_tmul', cnj_t, cnj_t, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]

theorem cnj_T (w : W) (x : ROTHOM.VC B) : cnj B ((TT w) x) = (TT w) (cnj B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c v => rw [LinearMap.baseChange_tmul, cnj_t, cnj_t, LinearMap.baseChange_tmul]

theorem mlt_conj_le (w : W) (z : ℂ) : mlt cs w z ≤ mlt cs w (starRingEnd ℂ z) := by
  let E := Module.End.eigenspace (TT w) z
  let E' := Module.End.eigenspace (TT w) (starRingEnd ℂ z)
  let f : E.restrictScalars ℝ →ₗ[ℝ] E'.restrictScalars ℝ := (cnj B).restrict fun x hx => by
    have h1 : (TT w) x = z • x := Module.End.mem_eigenspace_iff.1 hx
    refine Module.End.mem_eigenspace_iff.2 ?_
    rw [← cnj_T, h1, cnj_smul]
  have hf : Function.Injective f := fun x y h => Subtype.ext (by
    have h1 : cnj B x.1 = cnj B y.1 := congrArg Subtype.val h
    rw [← cnj_cnj x.1, h1, cnj_cnj])
  have h := LinearMap.finrank_le_finrank_of_injective hf
  have e : ∀ F : Submodule ℂ (ROTHOM.VC B), Module.finrank ℝ (F.restrictScalars ℝ) = 2 * Module.finrank ℂ F := fun F => by
    rw [← Complex.finrank_real_complex]; exact (Module.finrank_mul_finrank ℝ ℂ F).symm
  rw [e, e] at h
  exact Nat.le_of_mul_le_mul_left h two_pos

theorem mlt_conj (w : W) (z : ℂ) : mlt cs w (starRingEnd ℂ z) = mlt cs w z :=
  le_antisymm (by have := mlt_conj_le cs w (starRingEnd ℂ z); rwa [Complex.conj_conj] at this) (mlt_conj_le cs w z)

theorem dimVC : Module.finrank ℂ (ROTHOM.VC B) = Fintype.card B := by
  rw [Module.finrank_baseChange, Module.finrank_finsupp_self]

omit [Fintype B] in
theorem disj (w : W) {z : ℂ} (hz : starRingEnd ℂ z ≠ z) : Disjoint (Module.End.eigenspace (TT w) z) (Module.End.eigenspace (TT w) (starRingEnd ℂ z)) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  rw [Module.End.mem_eigenspace_iff] at hx hx'
  rw [hx] at hx'
  have : (z - starRingEnd ℂ z) • x = 0 := by rw [sub_smul, hx', sub_self]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz.symm)

/-- a non-real eigenvalue takes at most half of the dimension -/
theorem two_mlt (w : W) {z : ℂ} (hz : starRingEnd ℂ z ≠ z) : 2 * mlt cs w z ≤ Fintype.card B := by
  have h := Submodule.finrank_add_finrank_le_of_disjoint (disj cs w hz)
  have h2 := mlt_conj cs w z
  rw [dimVC] at h
  unfold mlt at h2 ⊢; omega

omit [Fintype B] in
theorem tm_inj {u v : B →₀ ℝ} (h : (1 : ℂ) ⊗ₜ[ℝ] u = (1 : ℂ) ⊗ₜ[ℝ] v) : u = v := by
  have h1 := congrArg (ROTHOM.thE B) h
  rw [ROTHOM.thE_tmul, ROTHOM.thE_tmul] at h1
  simpa using congrArg Prod.fst h1

/-- if it takes half of the dimension, `w` satisfies the real quadratic equation of `z` -/
theorem quad (w : W) {z : ℂ} (hz : starRingEnd ℂ z ≠ z) (h : 2 * mlt cs w z = Fintype.card B) (v : B →₀ ℝ) :
    ρ cs w (ρ cs w v) = (2 * z.re) • ρ cs w v - (Complex.normSq z) • v := by
  set E := Module.End.eigenspace (TT w) z with hE
  set E' := Module.End.eigenspace (TT w) (starRingEnd ℂ z) with hE'
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq E E'
  rw [(disj cs w hz).eq_bot, finrank_bot] at h3
  have h2 : Module.finrank ℂ E' = Module.finrank ℂ E := mlt_conj cs w z
  have h : 2 * Module.finrank ℂ E = Fintype.card B := h
  have htop : E ⊔ E' = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [dimVC]; omega
  have hx : ∀ x : ROTHOM.VC B, (TT w) ((TT w) x) = ((2 * z.re : ℝ) : ℂ) • (TT w) x - ((Complex.normSq z : ℝ) : ℂ) • x := by
    intro x
    have hxm : x ∈ E ⊔ E' := by rw [htop]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxm
    have ha := Module.End.mem_eigenspace_iff.1 ha
    have hb := Module.End.mem_eigenspace_iff.1 hb
    have e1 : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z := (Complex.add_conj z).symm
    have e2 : ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z := (Complex.mul_conj z).symm
    rw [map_add, ha, hb, map_add, map_smul, map_smul, ha, hb, e1, e2]
    module
  have h4 := hx ((1 : ℂ) ⊗ₜ[ℝ] v)
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] at h4
  refine tm_inj ?_
  rw [h4, TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  congr 2 <;> simp

/-- the converse for `z = i`: `w² = -1` -/
theorem mlt_I (w : W) (h : ∀ v, ρ cs w (ρ cs w v) = -v) : 2 * mlt cs w Complex.I = Fintype.card B := by
  have hz : starRingEnd ℂ Complex.I ≠ Complex.I := by
    rw [Complex.conj_I]; intro h
    have := congrArg Complex.im h; norm_num at this
  refine le_antisymm (two_mlt cs w hz) ?_
  have h2 := mlt_conj cs w Complex.I
  have hx : ∀ x : ROTHOM.VC B, (TT w) ((TT w) x) = -x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]
    | tmul c v => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h, TensorProduct.tmul_neg]
  have htop : Module.End.eigenspace (TT w) Complex.I ⊔ Module.End.eigenspace (TT w) (starRingEnd ℂ Complex.I) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hI := Complex.I_mul_I
    refine Submodule.mem_sup.2 ⟨(1 / 2 : ℂ) • (x - Complex.I • (TT w) x), Module.End.mem_eigenspace_iff.2 ?_, (1 / 2 : ℂ) • (x + Complex.I • (TT w) x), Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · rw [map_smul, map_sub, map_smul, hx]
      generalize (TT w) x = y
      match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * hI | linear_combination -(1 / 2 : ℂ) * hI
    · rw [map_smul, map_add, map_smul, hx, Complex.conj_I]
      generalize (TT w) x = y
      match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * hI | linear_combination -(1 / 2 : ℂ) * hI
    · module
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (Module.End.eigenspace (TT w) Complex.I) (Module.End.eigenspace (TT w) (starRingEnd ℂ Complex.I))
  rw [htop, finrank_top, dimVC] at h3
  unfold mlt at h2 ⊢; omega

/-- the eigenvalue `-1`: the multiplicity is `dim Fix(-w)` -/
theorem mlt_neg (w : W) : mlt cs w (-1) = Module.finrank ℝ (fixN cs w) := by
  have e : ((fixN cs w).prod (fixN cs w)).comap (ROTHOM.thE B : ROTHOM.VC B →ₗ[ℝ] _) = (Module.End.eigenspace (TT w) (-1)).restrictScalars ℝ := by
    ext x
    have h1 : ROTHOM.thE B ((TT w) x) = (ρ cs w (ROTHOM.thE B x).1, ρ cs w (ROTHOM.thE B x).2) := by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact Prod.ext (map_zero _).symm (map_zero _).symm
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; simp
      | tmul c v => rw [LinearMap.baseChange_tmul, ROTHOM.thE_tmul, ROTHOM.thE_tmul, map_smul, map_smul]
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Module.End.mem_eigenspace_iff, neg_one_smul, ← (ROTHOM.thE B).injective.eq_iff, h1, map_neg, Submodule.mem_prod,
      LinearEquiv.coe_coe, Prod.ext_iff]
    unfold fixN
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg, Prod.fst_neg, Prod.snd_neg]
  have h1 := (LinearEquiv.ofSubmodule' (ROTHOM.thE B) ((fixN cs w).prod (fixN cs w))).finrank_eq
  have h2 : Module.finrank ℝ ((fixN cs w).prod (fixN cs w)) = Module.finrank ℝ (fixN cs w) + Module.finrank ℝ (fixN cs w) := by
    have h := LinearMap.finrank_range_of_inj (f := (fixN cs w).subtype.prodMap (fixN cs w).subtype) (Prod.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)
    rw [LinearMap.range_prodMap, Submodule.range_subtype] at h
    have := Module.Free.of_divisionRing ℝ (fixN cs w)
    exact h.trans (Module.finrank_prod (R := ℝ) (M := fixN cs w) (M' := fixN cs w))
  rw [e, h2] at h1
  have h3 := Module.finrank_mul_finrank ℝ ℂ (Module.End.eigenspace (TT w) (-1))
  rw [Complex.finrank_real_complex] at h3
  have h5 : 2 * mlt cs w (-1) = Module.finrank ℝ (fixN cs w) + Module.finrank ℝ (fixN cs w) := h3.trans h1
  omega

end Mult

end A3EASY

namespace A3EASY

open F1 F16 F18 P3HT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem zz_conj (h k : ℕ) : starRingEnd ℂ (zz h k) = (zz h k)⁻¹ := by
  unfold zz
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

/-- the dimension: the multiplicity minus 1, for both rotations -/
theorem dimOK (Q : CoxFactor) (F : Refl) (k : ℕ) (w : Q.G) : IsComplex (OK Q F k w) ∧ dim (OK Q F k w) = (mlt Q.cs w (zz Q.chi.order k) : ℤ) - 1 := by
  refine ⟨or_cx (cpf_isComplex Q.cs Q.chi) _, ?_⟩
  have row : ∀ j, dim (orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (j, w))) = (mlt Q.cs w (zz Q.chi.order j)⁻¹ : ℤ) - 1 := fun j => by
    have h1 := (ROTCM.unitProof_ROTCM.1 Q j w).2.2
    rw [ROTHOM.finrank_rowFix, ROTHOM.EC_one] at h1
    have e : (ROTHOM.zeta Q.chi) ^ (2 * j) = zz Q.chi.order j := by
      unfold ROTHOM.zeta zz; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [e] at h1
    have h2 : RT.eigD Q.cs w (zz Q.chi.order j)⁻¹ = mlt Q.cs w (zz Q.chi.order j)⁻¹ := rfl
    dsimp only at h1
    rw [h2] at h1; push_cast at h1; linarith
  have hact : ∀ v ∈ verts (cpf Q.cs Q.chi), act Q.cs w v ∈ verts (cpf Q.cs Q.chi) := fun v hv => F56.Base.act_mem_verts Q w hv
  cases F
  · have h1 : OK Q Refl.S k w = orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi ((Q.chi.order + 1) * k, w)) := by
      refine F56.Base.orbitC_congr _ (cpf_isComplex Q.cs Q.chi) _ _ fun v hv => ?_
      have h1 := HXP3HT.r0_s_iter Q k (hact v hv)
      have h2 : ∀ (q : ℕ), ∀ z ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) * q] z = z := fun q z hz => by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, HXP3HT.rx_period Q hz, ih]
      have h3 := h2 k _ (HXP3HT.r0_iter_mem Q Refl.S k (hact v hv))
      rw [show (Q.chi.order + 2) * k = (Q.chi.order + 1) * k + k by ring, Function.iterate_add_apply, h1] at h3
      exact h3.symm
    rw [h1, row]
    congr 3
    refine inv_eq_of_mul_eq_one_left ?_
    unfold zz
    rw [← Complex.exp_add]
    refine Complex.exp_eq_one_iff.2 ⟨k, ?_⟩
    have : (Q.chi.order : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : Q.chi.order + 2 ≠ 0)
    push_cast; field_simp; ring
  · have h1 : OK Q Refl.SR k w = orbitC (cpf Q.cs Q.chi) (ROTCM.rowT Q.chi (k, w)) :=
      F56.Base.orbitC_congr _ (cpf_isComplex Q.cs Q.chi) _ _ fun v hv => HXP3HT.r0_sr_iter Q k (hact v hv)
    rw [h1, row, ← zz_conj, mlt_conj]

/-- a complex with a nonempty face has dimension at least 0 -/
theorem mlt_pos {V : Type} [LinearOrder V] {K : Finset (Finset V)} {μ : ℕ} (hd : dim K = (μ : ℤ) - 1) (h : ∃ A ∈ K, A.Nonempty) : 1 ≤ μ := by
  obtain ⟨A, hA, hn⟩ := h
  have h1 : A.card ≤ K.sup Finset.card := Finset.le_sup (f := Finset.card) hA
  have h2 := hn.card_pos
  unfold dim at hd; omega

/-- `exp(2πi k/(h + 2))` is not real for `0 < k < h + 2`, `2 k ≠ h + 2` -/
theorem zz_im {h k : ℕ} (h0 : 0 < k) (h1 : k < h + 2) (h2 : 2 * k ≠ h + 2) : starRingEnd ℂ (zz h k) ≠ zz h k := by
  intro e
  have h3 := (REM3.im_zero (h + 2) k (by omega)).1 (by push_cast; exact Complex.conj_eq_iff_im.1 e)
  obtain ⟨q, hq⟩ := h3
  have : q < 2 := by by_contra hc; have : (h + 2) * 2 ≤ (h + 2) * q := Nat.mul_le_mul_left _ (by omega); omega
  interval_cases q <;> omega

theorem order_of (Q : CoxFactor) {n N : ℕ} (hB : Fintype.card Q.B = n) (hN : (F26.positiveRoots Q.cs).ncard = N) (hn : 0 < n) {h : ℕ} (hh : 2 * N = n * h) : Q.chi.order = h := by
  have h1 := FLATSUM.card_RR Q.cs Q.irr Q.chi
  have h2 := F26.Opt.ncard_roots Q.cs
  have h3 : (F16.roots Q.cs).ncard = (F26.roots Q.cs).ncard := rfl
  rw [hN, hh] at h2
  rw [hB] at h1
  exact Nat.eq_of_mul_eq_mul_left hn (h1.symm.trans h2)

section Types
variable (Q : CoxFactor)

theorem orders : (∀ ν : Q.B ≃ Fin 2, OfType Q ν REM3.mB2 → Q.chi.order = 4) ∧ (∀ ν : Q.B ≃ Fin 3, OfType Q ν REM3.mA3 → Q.chi.order = 4) ∧
    (∀ ν : Q.B ≃ Fin 3, OfType Q ν REM3.mB3 → Q.chi.order = 6) ∧ ∀ ν : Q.B ≃ Fin 4, OfType Q ν REM3.mD4 → Q.chi.order = 6 := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := REM3.unitProof_JI.1 Q.B Q.G Q.M Q.cs
  have c : ∀ {n}, (Q.B ≃ Fin n) → Fintype.card Q.B = n := fun ν => by rw [Fintype.card_congr ν, Fintype.card_fin]
  exact ⟨fun ν h => order_of Q (c ν) (h1 ν h).2 (by omega) (by norm_num), fun ν h => order_of Q (c ν) (h2 ν h).2 (by omega) (by norm_num),
    fun ν h => order_of Q (c ν) (h3 ν h).2 (by omega) (by norm_num), fun ν h => order_of Q (c ν) (h4 ν h).2 (by omega) (by norm_num)⟩

end Types

end A3EASY

namespace A3EASY

open F1 F16 F18 P3HT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

section Int
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {n : ℕ} {ν : B ≃ Fin n} {C : Fin n → Fin n → REM3.Z2}

omit [Fintype B] [Finite W] in
theorem repm (g h : W) (v : B →₀ ℝ) : ρ cs (g * h) v = ρ cs g (ρ cs h v) := by rw [map_mul]; rfl

theorem rep_vec (hC : REM3.IsCart M ν C) (k : Fin n) (x : Fin n → REM3.Z2) : ρ cs (cs.simple (ν.symm k)) (REM3.vec ν x) = REM3.vec ν (REM3.rf C k x) :=
  REM3.rep_vec hC k x

theorem word_vec (hC : REM3.IsCart M ν C) (l : List (Fin n)) (x : Fin n → REM3.Z2) : ρ cs (cs.wordProd (l.map ν.symm)) (REM3.vec ν x) = REM3.vec ν (REM3.rfw C l x) :=
  REM3.word_vec hC l x

omit [Group W] [Finite W] in
theorem vec_sr (k : Fin n) : REM3.vec ν (REM3.sr k) = (simpleRoot (ν.symm k) : B →₀ ℝ) := REM3.vec_sr k

/-- whole coordinates stay whole -/
theorem int_act (hC : REM3.IsCart M ν C) (hc : ∀ k l, ∃ c : ℤ, C k l = c) (g : W) :
    ∀ a : Fin n → ℤ, ∃ b : Fin n → ℤ, ρ cs g (REM3.vec ν fun l => (a l : REM3.Z2)) = REM3.vec ν fun l => (b l : REM3.Z2) := by
  choose c hc using hc
  refine cs.simple_induction_left (p := fun g => ∀ a : Fin n → ℤ, ∃ b : Fin n → ℤ, ρ cs g (REM3.vec ν fun l => (a l : REM3.Z2)) = REM3.vec ν fun l => (b l : REM3.Z2)) g ?_ ?_
  · intro a; exact ⟨a, by rw [map_one]; rfl⟩
  · intro g i ih a
    obtain ⟨b, hb⟩ := ih a
    refine ⟨fun m => if m = ν i then b m - ∑ l, c (ν i) l * b l else b m, ?_⟩
    have h := rep_vec cs hC (ν i) fun l => (b l : REM3.Z2)
    rw [ν.symm_apply_apply] at h
    rw [repm, hb, h]
    congr 1
    funext m
    unfold REM3.rf
    by_cases hmi : m = ν i
    · simp only [if_pos hmi, hc]; push_cast; rfl
    · simp only [if_neg hmi]

/-- the diagonal entries of `g` are whole numbers -/
theorem int_diag (hC : REM3.IsCart M ν C) (hc : ∀ k l, ∃ c : ℤ, C k l = c) (g : W) (k : Fin n) : ∃ z : ℤ, ρ cs g (simpleRoot (ν.symm k)) (ν.symm k) = z := by
  obtain ⟨b, hb⟩ := int_act cs hC hc g fun l => if l = k then 1 else 0
  refine ⟨b k, ?_⟩
  have h : (REM3.vec ν fun l => (((if l = k then 1 else 0 : ℤ)) : REM3.Z2)) = simpleRoot (ν.symm k) := by
    rw [← vec_sr]; congr 1; funext l; unfold REM3.sr; split_ifs <;> simp
  rw [← h, hb, REM3.vec_at, map_intCast]

end Int

section D4

/-- in type `D₄`: an eigenvalue `exp(2πi k/8)`, `k` not 0 and not 4, of multiplicity 2 is `i` or `-i`, and `w² = -1` -/
theorem d4_sq (Q : CoxFactor) (ν : Q.B ≃ Fin 4) (hm : OfType Q ν REM3.mD4) {k : ℕ} (h0 : 0 < k) (h1 : k < 8) (h4 : k ≠ 4) (w : Q.G) (h : mlt Q.cs w (zz 6 k) = 2) :
    (k = 2 ∨ k = 6) ∧ ∀ v, ρ Q.cs w (ρ Q.cs w v) = -v := by
  have hz := zz_im (h := 6) h0 h1 (by omega)
  have hq := quad Q.cs w hz (by rw [h, Fintype.card_congr ν, Fintype.card_fin])
  have hn : Complex.normSq (zz 6 k) = 1 := by
    have h5 := Complex.mul_conj (zz 6 k)
    rw [zz_conj, mul_inv_cancel₀ (show zz 6 k ≠ 0 from Complex.exp_ne_zero _)] at h5
    exact_mod_cast h5.symm
  have hr : (zz 6 k).re = Real.cos (k * (Real.pi / 4)) := by
    have e : zz 6 k = Complex.exp (((k * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by unfold zz; congr 1; push_cast; ring
    rw [e, Complex.exp_ofReal_mul_I_re]
  rw [hn, hr] at hq
  have hC : REM3.IsCart Q.M ν (fun k l => REM3.ct (REM3.mD4 k l)) := REM3.cart_of hm (by decide)
  have hc : ∀ k l : Fin 4, ∃ c : ℤ, REM3.ct (REM3.mD4 k l) = c := by
    have : ∀ k l : Fin 4, REM3.ct (REM3.mD4 k l) = ((REM3.ct (REM3.mD4 k l)).re : ℤ) := by decide +kernel
    exact fun k l => ⟨_, this k l⟩
  -- the number `2 cos(πk/4)` is whole
  obtain ⟨a, ha⟩ := int_diag Q.cs hC hc w 0
  obtain ⟨b, hb⟩ := int_diag Q.cs hC hc w⁻¹ 0
  have h6 := hq (ρ Q.cs w⁻¹ (simpleRoot (ν.symm 0)))
  have h7 : ∀ x, ρ Q.cs w (ρ Q.cs w⁻¹ x) = x := fun x => by rw [← repm, mul_inv_cancel, map_one]; rfl
  rw [h7] at h6
  have h8 := congrArg (fun f => f (ν.symm 0)) h6
  have hs : (simpleRoot (ν.symm 0) : Q.B →₀ ℝ) (ν.symm 0) = 1 := Finsupp.single_eq_same
  rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, ha, hs, hb, smul_eq_mul, mul_one, one_smul] at h8
  have h9 : 2 * Real.cos (k * (Real.pi / 4)) = ((a + b : ℤ) : ℝ) := by push_cast; linarith
  have h10 : (2 * Real.cos (k * (Real.pi / 4))) ^ 2 = 2 + 2 * Real.cos (k * (Real.pi / 2)) := by
    rw [mul_pow, Real.cos_sq, show 2 * ((k : ℝ) * (Real.pi / 4)) = k * (Real.pi / 2) by ring]; ring
  rcases Nat.even_or_odd k with he | ho
  · have h11 : k = 2 ∨ k = 6 := by obtain ⟨q, hq⟩ := he; omega
    refine ⟨h11, fun v => ?_⟩
    have h12 : Real.cos (k * (Real.pi / 4)) = 0 := by
      refine Real.cos_eq_zero_iff.2 ?_
      rcases h11 with rfl | rfl
      · exact ⟨0, by push_cast; ring⟩
      · exact ⟨1, by push_cast; ring⟩
    rw [hq v, h12]; simp
  · exfalso
    have h12 : Real.cos (k * (Real.pi / 2)) = 0 := by
      obtain ⟨q, rfl⟩ := ho
      exact Real.cos_eq_zero_iff.2 ⟨q, by push_cast; ring⟩
    rw [h9, h12] at h10
    have h13 : (a + b) ^ 2 = 2 := by have : (((a + b) ^ 2 : ℤ) : ℝ) = (2 : ℤ) := by push_cast at h10 ⊢; linarith
                                     exact_mod_cast this
    have h14 : (a + b) ≤ 1 := by nlinarith
    have h15 : -1 ≤ (a + b) := by nlinarith
    interval_cases (a + b) <;> omega

/-- in type `D₄`: the elements of square `-1` are one class -/
theorem d4_cls (Q : CoxFactor) (ν : Q.B ≃ Fin 4) (hm : OfType Q ν REM3.mD4) (w : Q.G) : (∀ v, ρ Q.cs w (ρ Q.cs w v) = -v) ↔ IsConj (w22 Q ν) w := by
  have hC : REM3.IsCart Q.M ν (fun k l => REM3.ct (REM3.mD4 k l)) := REM3.cart_of hm (by decide)
  obtain ⟨κ, hκ, hcard, hrep, -⟩ := REM3.unitProof_TABD4.1 Q ν hm
  have h8 : κ (w22 Q ν) = 8 := hrep.2.2.2.2.2.2.2.2.1
  have hsq : {g : Q.G | ∀ v, ρ Q.cs (g ^ 2) v = -v}.ncard = 12 := REM3.unitProof_D4SQ Q.B Q.G Q.M Q.cs ν hm
  have hw : ∀ v, ρ Q.cs (w22 Q ν) (ρ Q.cs (w22 Q ν) v) = -v := by
    have e : ρ Q.cs (w22 Q ν * w22 Q ν) = -LinearMap.id := by
      refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
      change ρ Q.cs (w22 Q ν * w22 Q ν) (simpleRoot b) = -simpleRoot b
      obtain ⟨k, rfl⟩ := ν.symm.surjective b
      unfold w22
      rw [repm, ← vec_sr, word_vec Q.cs hC, word_vec Q.cs hC, ← REM3.vec_neg]
      congr 1
      revert k; decide +kernel
    intro v
    rw [← repm, e]; rfl
  have hsub : {g : Q.G | κ g = 8} ⊆ {g : Q.G | ∀ v, ρ Q.cs (g ^ 2) v = -v} := by
    intro g hg v
    obtain ⟨c, hc⟩ := isConj_iff.1 ((hκ (w22 Q ν) g).2 (h8.trans (Eq.symm hg)))
    rw [← hc, conj_pow, pow_two, repm, repm, repm, hw, map_neg, ← repm, mul_inv_cancel, map_one]; rfl
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hsq, hcard 8]; decide) (Set.toFinite _)
  rw [hκ, h8]
  constructor
  · intro h
    have : w ∈ {g : Q.G | κ g = 8} := by rw [heq]; intro v; rw [pow_two, repm]; exact h v
    exact Eq.symm this
  · intro h
    have : w ∈ {g : Q.G | ∀ v, ρ Q.cs (g ^ 2) v = -v} := by rw [← heq]; exact h.symm
    intro v; have h2 := this v; rwa [pow_two, repm] at h2

theorem d4_mlt (Q : CoxFactor) (ν : Q.B ≃ Fin 4) (hm : OfType Q ν REM3.mD4) {k : ℕ} (h0 : 0 < k) (h1 : k < 8) (h4 : k ≠ 4) (w : Q.G) :
    mlt Q.cs w (zz 6 k) ≤ 2 ∧ (mlt Q.cs w (zz 6 k) = 2 ↔ (k = 2 ∨ k = 6) ∧ IsConj (w22 Q ν) w) := by
  have hz := zz_im (h := 6) h0 h1 (by omega)
  have h2 := two_mlt Q.cs w hz
  rw [Fintype.card_congr ν, Fintype.card_fin] at h2
  refine ⟨by omega, fun h => ⟨(d4_sq Q ν hm h0 h1 h4 w h).1, (d4_cls Q ν hm w).1 (d4_sq Q ν hm h0 h1 h4 w h).2⟩, fun ⟨h5, h6⟩ => ?_⟩
  have h7 := mlt_I Q.cs w ((d4_cls Q ν hm w).2 h6)
  rw [Fintype.card_congr ν, Fintype.card_fin] at h7
  have e2 : zz 6 2 = Complex.I := by
    rw [← Complex.exp_pi_div_two_mul_I]; unfold zz; congr 1; push_cast; ring
  have e6 : zz 6 6 = starRingEnd ℂ Complex.I := by
    have : zz 6 6 = starRingEnd ℂ (zz 6 2) := by
      rw [zz_conj]; refine eq_inv_of_mul_eq_one_left ?_
      unfold zz; rw [← Complex.exp_add]
      refine Complex.exp_eq_one_iff.2 ⟨1, ?_⟩
      push_cast; ring
    rw [this, e2]
  rcases h5 with rfl | rfl
  · rw [e2]; omega
  · rw [e6, mlt_conj]; omega

end D4

end A3EASY

namespace A3EASY

open F1 F16 F18 P3HT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

section A3
variable (Q : CoxFactor) (ν : Q.B ≃ Fin 3)

theorem form_c {n : ℕ} (ν : Q.B ≃ Fin n) {C : Fin n → Fin n → REM3.Z2} (hC : REM3.IsCart Q.M ν C) (k : Fin n) (x : Q.B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (ν.symm k)) x = ∑ l, REM3.ev (C k l) * x (ν.symm l) := by
  have h : x = ∑ l, x (ν.symm l) • (simpleRoot (ν.symm l) : Q.B →₀ ℝ) := REM3.vext (ν := ν) fun m => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · rw [Finsupp.smul_apply, show (simpleRoot (ν.symm m) : Q.B →₀ ℝ) (ν.symm m) = 1 from Finsupp.single_eq_same]; simp
    · intro k _ hk
      rw [Finsupp.smul_apply, show (simpleRoot (ν.symm k) : Q.B →₀ ℝ) (ν.symm m) = 0 from Finsupp.single_eq_of_ne fun h => hk (ν.symm.injective h).symm]; simp
    · intro h; exact absurd (Finset.mem_univ m) h
  conv_lhs => rw [h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hC k l, map_smul, smul_eq_mul]
  change _ = 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm l)) * _
  ring

variable (hm : OfType Q ν REM3.mA3)
include hm

/-- the three simple reflections of `A₃` in coordinates -/
theorem sA (x : Q.B →₀ ℝ) :
    (ρ Q.cs (Q.cs.simple (ν.symm 0)) x (ν.symm 0) = -x (ν.symm 0) + x (ν.symm 1) ∧ ρ Q.cs (Q.cs.simple (ν.symm 0)) x (ν.symm 1) = x (ν.symm 1) ∧
      ρ Q.cs (Q.cs.simple (ν.symm 0)) x (ν.symm 2) = x (ν.symm 2)) ∧
    (ρ Q.cs (Q.cs.simple (ν.symm 1)) x (ν.symm 0) = x (ν.symm 0) ∧ ρ Q.cs (Q.cs.simple (ν.symm 1)) x (ν.symm 1) = x (ν.symm 0) - x (ν.symm 1) + x (ν.symm 2) ∧
      ρ Q.cs (Q.cs.simple (ν.symm 1)) x (ν.symm 2) = x (ν.symm 2)) ∧
    (ρ Q.cs (Q.cs.simple (ν.symm 2)) x (ν.symm 0) = x (ν.symm 0) ∧ ρ Q.cs (Q.cs.simple (ν.symm 2)) x (ν.symm 1) = x (ν.symm 1) ∧
      ρ Q.cs (Q.cs.simple (ν.symm 2)) x (ν.symm 2) = x (ν.symm 1) - x (ν.symm 2)) := by
  have hC : REM3.IsCart Q.M ν (fun k l => REM3.ct (REM3.mA3 k l)) := REM3.cart_of hm (by decide)
  have key : ∀ k m, ρ Q.cs (Q.cs.simple (ν.symm k)) x (ν.symm m) = x (ν.symm m) - (∑ l, REM3.ev (REM3.ct (REM3.mA3 k l)) * x (ν.symm l)) * if m = k then 1 else 0 := fun k m => by
    rw [F16.Glue.geometricRepresentation_simple_apply, form_c Q ν hC, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    congr 2
    split_ifs with h
    · rw [h]; exact Finsupp.single_eq_same
    · exact Finsupp.single_eq_of_ne fun h' => h (ν.symm.injective h')
  have e : ∀ k l, REM3.ev (REM3.ct (REM3.mA3 k l)) = (![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]] : Fin 3 → Fin 3 → ℝ) k l := by
    have e2 : REM3.ev 2 = 2 := map_ofNat _ 2
    intro k l; fin_cases k <;> fin_cases l <;> simp [REM3.ct, REM3.mA3, e2]
  simp only [key, e, Fin.sum_univ_three]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> ring

omit hm in
theorem mem_fixN (w : Q.G) (x : Q.B →₀ ℝ) : x ∈ fixN Q.cs w ↔ ρ Q.cs w x (ν.symm 0) = -x (ν.symm 0) ∧ ρ Q.cs w x (ν.symm 1) = -x (ν.symm 1) ∧ ρ Q.cs w x (ν.symm 2) = -x (ν.symm 2) := by
  unfold fixN
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ => REM3.vext (ν := ν) fun k => ?_⟩
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

omit hm in
theorem fixN_conj {a b : Q.G} (h : IsConj a b) : Module.finrank ℝ (fixN Q.cs a) = Module.finrank ℝ (fixN Q.cs b) := by
  have key : ∀ {a b : Q.G}, IsConj a b → Module.finrank ℝ (fixN Q.cs a) ≤ Module.finrank ℝ (fixN Q.cs b) := fun {a b} h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    let f : fixN Q.cs a →ₗ[ℝ] fixN Q.cs (c * a * c⁻¹) := (ρ Q.cs c).restrict fun x hx => by
      unfold fixN at hx ⊢
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hx ⊢
      rw [← repm, mul_assoc, inv_mul_cancel, mul_one, repm, hx, map_neg]
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y h => Subtype.ext ?_
    have h1 : ρ Q.cs c x.1 = ρ Q.cs c y.1 := congrArg Subtype.val h
    have h2 := congrArg (ρ Q.cs c⁻¹) h1
    rwa [← repm, ← repm, inv_mul_cancel, map_one] at h2
  exact le_antisymm (key h) (key h.symm)

omit hm in
/-- a space on which one coordinate is one-to-one has dimension at most 1 -/
theorem le_one (w : Q.G) (k : Fin 3) (h : ∀ x ∈ fixN Q.cs w, x (ν.symm k) = 0 → x = 0) : Module.finrank ℝ (fixN Q.cs w) ≤ 1 := by
  let f : fixN Q.cs w →ₗ[ℝ] ℝ := (Finsupp.lapply (ν.symm k)).comp (fixN Q.cs w).subtype
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (sub_eq_zero.1 (h (x.1 - y.1) (sub_mem x.2 y.2) (by
    rw [Finsupp.sub_apply, sub_eq_zero]; exact hxy)))
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- in type `A₃`: the eigenvalue `-1` has multiplicity 2 exactly on the class `(2, 2)` of `s₁s₃`, and at most 1 on the other classes -/
theorem a3_mlt (w : Q.G) : (IsConj (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) w → mlt Q.cs w (-1) = 2) ∧
    (¬ IsConj (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) w → mlt Q.cs w (-1) ≤ 1) := by
  rw [mlt_neg]
  obtain ⟨κ, hκ, -, ⟨h0, h1, h2, h3, h4⟩, -⟩ := REM3.unitProof_TAB3.1 Q ν hm
  have ext0 : ∀ x : Q.B →₀ ℝ, x (ν.symm 0) = 0 → x (ν.symm 1) = 0 → x (ν.symm 2) = 0 → x = 0 := fun x a b c => REM3.vext (ν := ν) fun k => by
    fin_cases k
    · exact a
    · exact b
    · exact c
  constructor
  · intro h
    rw [← fixN_conj Q h]
    have hx : fixN Q.cs (Q.cs.simple (ν.symm 0) * Q.cs.simple (ν.symm 2)) = LinearMap.ker (Finsupp.lapply (ν.symm 1) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) := by
      ext x
      rw [mem_fixN Q ν, LinearMap.mem_ker, Finsupp.lapply_apply, repm]
      obtain ⟨⟨a1, a2, a3⟩, -, -⟩ := sA Q ν hm (ρ Q.cs (Q.cs.simple (ν.symm 2)) x)
      obtain ⟨-, -, c1, c2, c3⟩ := sA Q ν hm x
      rw [a1, a2, a3, c1, c2, c3]
      constructor
      · rintro ⟨-, h, -⟩; linarith
      · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hr := LinearMap.finrank_range_add_finrank_ker (Finsupp.lapply (ν.symm 1) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ)
    have hs : LinearMap.range (Finsupp.lapply (ν.symm 1) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.2 fun t => ⟨Finsupp.single (ν.symm 1) t, by simp⟩
    rw [hs, finrank_top, Module.finrank_self, Module.finrank_finsupp_self, Fintype.card_congr ν, Fintype.card_fin] at hr
    rw [hx]; omega
  · intro h
    rw [hκ, h1] at h
    have hrep : ∀ g, κ g = κ w → Module.finrank ℝ (fixN Q.cs g) ≤ 1 → Module.finrank ℝ (fixN Q.cs w) ≤ 1 := fun g hg h => (fixN_conj Q ((hκ g w).2 hg)) ▸ h
    have hcase : κ w = 0 ∨ κ w = 1 ∨ κ w = 2 ∨ κ w = 3 ∨ κ w = 4 := by generalize κ w = c; revert c; decide
    rcases hcase with hc | hc | hc | hc | hc
    · refine hrep 1 (h0.trans hc.symm) (le_one Q ν _ 0 fun x hx h5 => ?_)
      obtain ⟨b0, b1, b2⟩ := (mem_fixN Q ν _ _).1 hx
      rw [map_one, Module.End.one_apply] at b0 b1 b2
      exact ext0 x h5 (by linarith) (by linarith)
    · exact absurd hc.symm h
    · refine hrep _ (h2.trans hc.symm) (le_one Q ν _ 0 fun x hx h5 => ?_)
      obtain ⟨b0, b1, b2⟩ := (mem_fixN Q ν _ _).1 hx
      obtain ⟨⟨a1, a2, a3⟩, -, -⟩ := sA Q ν hm x
      rw [a1] at b0; rw [a2] at b1; rw [a3] at b2
      exact ext0 x h5 (by linarith) (by linarith)
    · refine hrep _ (h3.trans hc.symm) (le_one Q ν _ 0 fun x hx h5 => ?_)
      obtain ⟨b0, b1, b2⟩ := (mem_fixN Q ν _ _).1 hx
      rw [repm] at b0 b1 b2
      obtain ⟨⟨a1, a2, a3⟩, -, -⟩ := sA Q ν hm (ρ Q.cs (Q.cs.simple (ν.symm 1)) x)
      obtain ⟨-, ⟨c1, c2, c3⟩, -⟩ := sA Q ν hm x
      rw [a1, c1, c2] at b0; rw [a2, c2] at b1; rw [a3, c3] at b2
      exact ext0 x h5 (by linarith) (by linarith)
    · refine hrep _ (h4.trans hc.symm) (le_one Q ν _ 0 fun x hx h5 => ?_)
      obtain ⟨b0, b1, b2⟩ := (mem_fixN Q ν _ _).1 hx
      rw [repm, repm] at b0 b1 b2
      obtain ⟨⟨a1, a2, a3⟩, -, -⟩ := sA Q ν hm (ρ Q.cs (Q.cs.simple (ν.symm 1)) (ρ Q.cs (Q.cs.simple (ν.symm 2)) x))
      obtain ⟨-, ⟨c1, c2, c3⟩, -⟩ := sA Q ν hm (ρ Q.cs (Q.cs.simple (ν.symm 2)) x)
      obtain ⟨-, -, d1, d2, d3⟩ := sA Q ν hm x
      rw [a1, c1, c2, d1, d2, d3] at b0; rw [a2, c2, d1, d2, d3] at b1; rw [a3, c3, d3] at b2
      exact ext0 x h5 (by linarith) (by linarith)

end A3

theorem rot1375 : ROT1375 := by
  intro Q F
  have fin : ∀ {h k : ℕ} {w : Q.G}, Q.chi.order = h → mlt Q.cs w (zz h k) ≤ 1 →
      mlt Q.cs w (zz h k) ≤ 1 ∧ ((∃ A ∈ OK Q F k w, A.Nonempty) → mlt Q.cs w (zz h k) = 1 ∧ dim (OK Q F k w) = 0) := fun {h k w} ho h1 => by
    refine ⟨h1, fun hn => ?_⟩
    have h2 := (dimOK Q F k w).2
    rw [ho] at h2
    have h3 := mlt_pos h2 hn
    have h4 : mlt Q.cs w (zz h k) = 1 := by omega
    exact ⟨h4, by rw [h2, h4]; norm_num⟩
  have two : ∀ {h k : ℕ} {w : Q.G}, Q.chi.order = h → mlt Q.cs w (zz h k) = 2 → mlt Q.cs w (zz h k) = 2 ∧ dim (OK Q F k w) = 1 := fun {h k w} ho h1 => by
    have h2 := (dimOK Q F k w).2
    rw [ho, h1] at h2; exact ⟨h1, by rw [h2]; norm_num⟩
  obtain ⟨o1, o2, o3, o4⟩ := orders Q
  refine ⟨fun k w => (dimOK Q F k w).2, fun ν hm => ⟨o1 ν hm, fun k w h0 h1 h2 => fin (o1 ν hm) ?_⟩, fun ν hm => ⟨o3 ν hm, fun k w h0 h1 h2 => fin (o3 ν hm) ?_⟩,
    fun ν hm => ⟨o2 ν hm, fun k w h0 h1 => ?_⟩, fun ν hm => ⟨o4 ν hm, fun w => (d4_cls Q ν hm w).symm, fun k w h0 h1 h2 => ?_⟩⟩
  · have h := two_mlt Q.cs w (zz_im (h := 4) h0 h1 (by omega))
    rw [Fintype.card_congr ν, Fintype.card_fin] at h; omega
  · have h := two_mlt Q.cs w (zz_im (h := 6) h0 h1 (by omega))
    rw [Fintype.card_congr ν, Fintype.card_fin] at h; omega
  · have h3 : zz 4 3 = -1 := by rw [← Complex.exp_pi_mul_I]; unfold zz; congr 1; push_cast; ring
    refine ⟨fun ⟨hk, hc⟩ => two (o2 ν hm) (by rw [hk, h3]; exact (a3_mlt Q ν hm w).1 hc), fun hne => fin (o2 ν hm) ?_⟩
    by_cases hk : k = 3
    · rw [hk, h3]; exact (a3_mlt Q ν hm w).2 fun hc => hne ⟨hk, hc⟩
    · have h := two_mlt Q.cs w (zz_im (h := 4) h0 h1 (by omega))
      rw [Fintype.card_congr ν, Fintype.card_fin] at h; omega
  · obtain ⟨h3, h4⟩ := d4_mlt Q ν hm h0 h1 h2 w
    exact ⟨fun h => two (o4 ν hm) (h4.2 h), fun h => fin (o4 ν hm) (by have : mlt Q.cs w (zz 6 k) ≠ 2 := fun h5 => h (h4.1 h5); omega)⟩

end A3EASY

namespace A3EASY

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Refl
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B} (hst : IsStar χ st)

include hM hm hst

theorem aut_Rk (l : ℕ) : IsAut χ st m (Rm χ st)^[l] := by
  have h := aut_R hM χ (by omega : 1 ≤ m) hst
  refine ⟨h.1.iterate l, ?_⟩
  induction l with
  | zero => intro A _; rw [Function.iterate_zero, Set.image_id]
  | succ l ih =>
    intro A hA
    rw [Function.iterate_succ', Set.image_comp, ih A hA]
    exact h.2 _ (Set.image_subset_iff.2 fun v hv => (h.1.iterate l).mapsTo (hA hv))

/-- a symmetry carries the faces of `K` onto the faces of `K` -/
theorem aut_K [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) {φ : Vt B → Vt B} (h : IsAut χ st m φ) (F : Finset (Vt B)) :
    F ∈ K ↔ ∃ s ∈ K, (F : Set (Vt B)) = φ '' (s : Set (Vt B)) := by
  classical
  constructor
  · intro hF
    obtain ⟨A, hA, hFA⟩ := (hK F).1 hF
    have hAV := fcs_vtx χ hA
    have hex : ∀ x ∈ F, ∃ y ∈ Vtx χ st m, φ y = x := fun x hx => h.1.surjOn (hAV (hFA hx))
    let A' : Set (Vt B) := {y | y ∈ Vtx χ st m ∧ φ y ∈ A}
    have hA' : φ '' A' = A := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy.2
      · intro hx; obtain ⟨y, hy, rfl⟩ := h.1.surjOn (hAV hx); exact ⟨y, ⟨hy, hx⟩, rfl⟩
    have hA'' : A' ∈ Fcs χ st m := (h.2 A' fun y hy => hy.1).2 (by rw [hA']; exact hA)
    choose! g hg1 hg2 using hex
    refine ⟨F.image g, (hK _).2 ⟨A', hA'', ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨hg1 x hx, by rw [hg2 x hx]; exact hFA hx⟩
    · rw [Finset.coe_image, Set.image_image]
      exact ((Set.image_congr fun x hx => hg2 x (Finset.mem_coe.1 hx)).trans (Set.image_id' _)).symm
  · rintro ⟨s, hs, e⟩
    obtain ⟨A, hA, hsA⟩ := (hK s).1 hs
    exact (hK F).2 ⟨φ '' A, (h.2 A (fcs_vtx χ hA)).1 hA, by rw [e]; exact Set.image_mono hsA⟩

theorem vK [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) : IsComplex K ∧ ∀ v ∈ verts K, v ∈ Vtx χ st m := by
  have hc : IsComplex K := by
    refine ⟨?_, fun s hs t hts => ?_⟩
    · obtain ⟨Φ, hD⟩ := dict_ex hM χ hm hst
      obtain ⟨A, hA, -⟩ := (hD.face ∅).2 ⟨∅, (X_cx hM χ hm).1, by simp⟩
      exact (hK ∅).2 ⟨A, hA, by simp⟩
    · obtain ⟨A, hA, h⟩ := (hK s).1 hs
      exact (hK t).2 ⟨A, hA, (Finset.coe_subset.2 hts).trans h⟩
  refine ⟨hc, fun v hv => ?_⟩
  obtain ⟨s, hs, hvs⟩ := (mem_v hc).1 hv
  obtain ⟨A, hA, h⟩ := (hK s).1 hs
  exact fcs_vtx χ hA (h hvs)

theorem kv [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) {φ : Vt B → Vt B} (h : ∀ A ∈ Fcs χ st m, φ '' A ∈ Fcs χ st m) {v : Vt B} (hv : v ∈ verts K) :
    φ v ∈ verts K := by
  have hc := (vK hM χ hm hst hK).1
  obtain ⟨s, hs, hvs⟩ := (mem_v hc).1 hv
  obtain ⟨A, hA, h1⟩ := (hK s).1 hs
  exact (mem_v hc).2 ⟨{φ v}, (hK _).2 ⟨_, h A hA, by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact ⟨v, h1 hvs, rfl⟩⟩, Finset.mem_singleton_self _⟩

/-- `R^l S₁ R^l = S₁` -/
theorem dihR (l : ℕ) {v : Vt B} (hv : v ∈ Vtx χ st m) : (Rm χ st)^[l] (S1 ((Rm χ st)^[l] v)) = S1 v := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h1 : (Rm χ st)^[l] v ∈ Vtx χ st m := (aut_Rk hM χ hm hst l).1.mapsTo hv
    rw [Function.iterate_succ_apply (Rm χ st) l (S1 _), Function.iterate_succ_apply' (Rm χ st) l v]
    have h2 : Rm χ st (S1 (Rm χ st ((Rm χ st)^[l] v))) = S1 ((Rm χ st)^[l] v) := by
      have h3 := S1RS1 hM χ hst (vS1 hM χ h1)
      rw [S1_S1 χ h1] at h3
      rw [h3, R_Ri hM χ hst (vS1 hM χ h1)]
    rw [h2, ih]

theorem refl_eq {v : Vt B} (hv : v ∈ Vtx χ st m) : S2 χ st v = (Rm χ st)^[m * χ.order + 1] (S1 v) ∧
    ∀ l : ℕ, (Rm χ st)^[2 * l] (S1 ((Rm χ st)^[l] v)) = (Rm χ st)^[l] (S1 v) ∧
      (Rm χ st)^[2 * l + 1] (S1 ((Rm χ st)^[l + 1] v)) = (Rm χ st)^[l + 1] (S2 χ st v) := by
  have h2 : Rm χ st (S2 χ st v) = S1 v := by rw [S2_eq]; exact R_Ri hM χ hst (vS1 hM χ hv)
  have h3 : S2 χ st v ∈ Vtx χ st m := by rw [S2_eq]; exact vRi hM χ hst (vS1 hM χ hv)
  refine ⟨?_, fun l => ⟨?_, ?_⟩⟩
  · rw [← h2, ← Function.iterate_succ_apply]; exact (R_L hM χ hst h3).symm
  · rw [two_mul, Function.iterate_add_apply, dihR hM χ hm hst l hv]
  · rw [show 2 * l + 1 = l + (l + 1) by omega, Function.iterate_add_apply, dihR hM χ hm hst (l + 1) hv, Function.iterate_succ_apply, h2]

theorem WR (w : W) (l : ℕ) {v : Vt B} (hv : v ∈ Vtx χ st m) : (Rm χ st)^[l] (Wa cs w v) = Wa cs w ((Rm χ st)^[l] v) := by
  have h19 := ((unitProof_VIII11M cs hM χ m hm).2 st hst).2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, cW, -⟩ := h19
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, (cW w _ ((aut_Rk hM χ hm hst l).1.mapsTo hv)).1]

theorem refl57 [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) (he : Even m) (k : ℕ) (w : W) :
    (Even k → PSD (orbitC K fun v => (Rm χ st)^[k] (S1 (Wa cs w v))) (Module.finrank ℝ (fixP cs w))) ∧
    (Odd k → PSD (orbitC K fun v => (Rm χ st)^[k] (S1 (Wa cs w v))) (Module.finrank ℝ (fixN cs w))) := by
  obtain ⟨hc, hV⟩ := vK hM χ hm hst hK
  have h1 : 1 ≤ m := by omega
  have vW : ∀ v ∈ verts K, Wa cs w v ∈ verts K := fun v hv => kv hM χ hm hst hK (fun A hA => fcs_W χ w hA) hv
  have go : ∀ (l : ℕ) (T T' : Vt B → Vt B), (∀ v ∈ verts K, T v ∈ verts K) → (∀ v ∈ verts K, T' ((Rm χ st)^[l] v) = (Rm χ st)^[l] (T v)) → ∀ d, PSD (orbitC K T) d → PSD (orbitC K T') d :=
    fun l T T' hT hcm d h => by
      have ha := aut_Rk hM χ hm hst l
      obtain ⟨b1, b2⟩ := orb_trans hc _ (ha.1.injOn.mono fun v hv => hV v (Finset.mem_coe.1 hv)) (aut_K hM χ hm hst hK ha) hT hcm
      exact PSD_iso (or_cx hc _) b1 b2 h
  obtain ⟨d1, d2'⟩ := d2 hM χ hm hst hK he w
  constructor
  · rintro ⟨l, rfl⟩
    refine go l _ _ (fun v hv => kv hM χ hm hst hK (fun A hA => fcs_S1 hM χ h1 hst hA) (vW v hv)) (fun v hv => ?_) _ d1
    rw [← WR hM χ hm hst w l (hV v hv), ← two_mul]
    exact ((refl_eq hM χ hm hst (hV _ (vW v hv))).2 l).1
  · rintro ⟨l, rfl⟩
    refine go (l + 1) _ _ (fun v hv => kv hM χ hm hst hK (fun A hA => fcs_S2 hM χ h1 hst hA) (vW v hv)) (fun v hv => ?_) _ d2'
    rw [← WR hM χ hm hst w (l + 1) (hV v hv)]
    exact ((refl_eq hM χ hm hst (hV _ (vW v hv))).2 l).2

end Refl

end A3EASY

namespace A3EASY

open F1 F16 F18 FUSS P1OF R3EVEN FUSSRAY VIII11M

theorem model : MODEL := by
  intro B W _ _ M _ _ cs hM χ m hm
  refine ⟨((unitProof_VIII11M cs hM χ m hm).1 : ∃! st : B → B, IsStar χ st), fun st hst => ?_⟩
  obtain ⟨Φ, hD⟩ := dict_ex hM χ hm hst
  obtain ⟨K, hK⟩ := K_ex χ hD
  exact ⟨⟨K, hK, fun K' hK' => Finset.ext fun F => (hK' F).trans (hK F).symm⟩, Φ, hD⟩

/-- Source. A step towards the fan paper, Corollary 8.3 (3) (reflections at even m) and Theorem 8.1 (1), (2) (one rotation, m >= 2), for the flat Y = V;
with the shellability that the print does not claim.

Hand proof. Six statements. `MODEL`: for m >= 2 the classes [x; y] and the vertices (a, y) are matched by a bijection Phi that carries faces to faces, commutes with W, and turns the printed
R, S_1, S_2 into the inverse of the rotation r, r^(L-m) S and r^(L-m+1) S, with L = mh + 2. `CONJ`: let m be even. Then L - m = 2c is even. As r^c S r^c = S,
S_1 r^c = r^(2c) S r^c = r^c S, and in the same way S_2 r^(c+1) = r^(c+1) (S r). So a power of the rotation, which commutes with W, carries the orbit complex of S w to that of
S_1 w, and the one of S r w to that of S_2 w. `THMD2`: for even m the orbit complexes of S w and S r w are pure and shellable of dimensions
dim Fix(w) - 1 and dim Fix(-w) - 1 (`unitProof_R3EVEN`, for the empty set of extra fixed points); an isomorphism keeps this. `REFL57`: from
R^l S_1 R^l = S_1 we get R^(2l) S_1 R^l = R^l S_1 and R^(2l+1) S_1 R^(l+1) = R^(l+1) S_2, with S_2 = R^(L-1) S_1. So R^k S_1 is conjugate by a power of R to S_1 for even k
and to S_2 for odd k, and `THMD2` gives the claim for each reflection. `ROT1838`: the map S_1 Phi conjugates R into the rotation r, so the orbit complex of R^k w is isomorphic to the one of
r^k w, and the theorem on the rotations at level m gives purity, the Cohen-Macaulay property, the dimension s - 1 and the rank (mh+1)^s; for k = 0 the
complex is shellable, and so is each Cohen-Macaulay complex of dimension at most 1, which is the case s <= 2. `ROT1375`: the dimension formula for m = 1, with the multiplicities
of the eigenvalues exp(2 pi i k/(h+2)) in the types B_2, A_3, B_3 and D_4: a non-real eigenvalue has at most half of the multiplicity n; in type D_4 multiplicity 2 forces
w^2 = -1, by the integrality of the diagonal entries, and the elements with w^2 = -1 are one class; in type A_3 the eigenvalue -1 has multiplicity 2 only on the class of s_1 s_3.

Fidelity. In the print the corollary has a flat Y with wY = Y and says "pure and Cohen-Macaulay"; here Y = V only, and the conclusion is stronger, "pure and shellable". The
printed route uses the lemma on complementary halves; the formal route for the reflections is the one above. The eigenvalue in `ROT1838` is exp(+2 pi i k/L), and the print has
exp(-2 pi i j/L); the multiplicities agree, because w is a real matrix. Part (2) of the corollary (duality) is not here. -/
theorem unitProof_A3EASY : UNIT_A3EASY :=
  ⟨model,
    fun B W _ _ M _ _ cs hM χ m hm he st hst => ⟨fun Φ hD v hv => conj hM χ hm hD he hv, fun K hK w => ⟨(d2_iso hM χ hm hst hK he w).2.1, (d2_iso hM χ hm hst hK he w).2.2.2⟩⟩,
    fun B W _ _ M _ _ cs hM χ m hm he st hst _ K hK w => d2 hM χ hm hst hK he w,
    fun B W _ _ M _ _ cs hM χ m hm he st hst => ⟨fun v hv => refl_eq hM χ hm hst hv, fun K hK k w => refl57 hM χ hm hst hK he k w⟩,
    fun B W _ _ M _ _ cs hM χ m hm st hst _ K hK k w => q5 hM χ hm hst hK k w,
    rot1375⟩

end A3EASY
