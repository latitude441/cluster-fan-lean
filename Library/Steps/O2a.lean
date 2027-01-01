/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ii2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1OD3

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The two maps `y` of Section 3.2: `y(a) = λ(a)` (`b = false`) or `y(a) = -λ(t_b a)` (`b = true`); -/
noncomputable def yM [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (a : B →₀ ℝ) : B →₀ ℝ :=
  if b then -TWU.lamV χ (F49.tauC χ true a) else TWU.lamV χ a

/-- a positive root orthogonal to `y(b)` for every `b ∈ C`, `b ≠ a` (chosen; unique by
Section 2.3). -/
noncomputable def wallR {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) : B →₀ ℝ :=
  Classical.epsilon fun r : B →₀ ℝ =>
    r ∈ positiveRoots cs ∧ ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (y a) = 0

open Classical in
/-- the sign of `(r^y_C(a), y(a))`, which is not `0`. -/
noncomputable def wallSign {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) : ℤ :=
  if 0 < F16.CoxeterMatrix.geometricForm M (wallR cs y C k) (y k) then 1 else -1

def IsNegRoot (cs : CoxeterSystem M W) (v : B →₀ ℝ) : Prop := -v ∈ positiveRoots cs

/-- `Φ^{y,+}_f`: the positive roots orthogonal to `y(a)` for all `a ∈ f`. -/
def PhiY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (y a) = 0}

/-- `Π^y_f`: the simple roots of `Φ^{y,+}_f`, the elements that are not a nonnegative combination of other elements. -/
def PiY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ PhiY cs y f ∧ ¬ ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (↑s : Set (B →₀ ℝ)) ⊆ PhiY cs y f \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}

open Classical in
/-- `W^y_f`, as the pointwise stabiliser of `y(f)` (Section 3.2: "In both cases `W^y_f` is the pointwise stabiliser of
`y(f)`, by Lemma 2.2"). -/
noncomputable def WY [Finite W] (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) : Finset W :=
  letI : Fintype W := Fintype.ofFinite W
  Finset.univ.filter fun w => ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs w (y a) = y a

open Classical in
/-- The face `{(a, z y(a)) : a ∈ f}` of `X`. -/
noncomputable def faceX (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) (z : W) :
    Finset (CPFVtx B) :=
  f.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs z (y a)⟩ : CPFVtx B)

open Classical in
/-- The complex `X` of Proposition 3.6: the faces `{(a, z y(a)) : a ∈ f}`, `f ∈ Γ`, `z ∈ W`. -/
noncomputable def Xc [Finite W] (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (Γ : Finset (Finset (B →₀ ℝ))) :
    Finset (Finset (CPFVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  (Γ ×ˢ (Finset.univ : Finset W)).image fun p => faceX cs y p.1 p.2

open Classical in
/-- `t(z, C) = {a ∈ C : e^y_C(a) = -1 or z r^y_C(a) ∈ -Φ⁺}`. -/
noncomputable def tY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (z : W) (C : Finset (B →₀ ℝ)) :
    Finset (B →₀ ℝ) :=
  C.filter fun a => wallSign cs y C a = -1 ∨
    IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs y C a))

open Classical in
/-- `D(C) = {a ∈ C : e^y_C(a) = -1}` (Proposition 3.6). -/
noncomputable def DY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (C : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  C.filter fun a => wallSign cs y C a = -1

/-- The `h`-polynomial `h(X; q) = Σ_φ q^{|φ|} (1 - q)^{n - |φ|}`, the sum over all faces `φ` (proof of Proposition 3.6). -/
noncomputable def hX {V : Type*} (K : Finset (Finset V)) (n : ℕ) : Polynomial ℤ :=
  ∑ φ ∈ K, Polynomial.X ^ φ.card * (1 - Polynomial.X) ^ (n - φ.card)

open Classical in
/-- `Des(W^y_f; q) = Σ_{g ∈ W^y_f} q^{des(g)}`, `des(g)` the number of simple roots `r ∈ Π^y_f` with `g r < 0` (the right
descents of `g` in the Coxeter group `W^y_f` with the simple reflections `t_r`, `r ∈ Π^y_f`). -/
noncomputable def DesY [Fintype B] [Finite W] (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ)
    (f : Finset (B →₀ ℝ)) : Polynomial ℤ :=
  ∑ g ∈ WY cs y f, Polynomial.X ^ ((aPos cs).filter fun r => r ∈ PiY cs y f ∧
    IsNegRoot cs (CoxeterSystem.geometricRepresentation cs g r)).card

def IsSheetList [Fintype B] (cs : CoxeterSystem M W) (Γ : Finset (Finset (B →₀ ℝ)))
    (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop) (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ)) (zs : ℕ → W) : Prop :=
  (∀ i < N, Cs i ∈ Γ ∧ (Cs i).card = Fintype.card B) ∧
  (∀ C ∈ Γ, C.card = Fintype.card B → ∀ z, ∃ i < N, Cs i = C ∧ zs i = z) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → zs i = zs j → i = j) ∧
  ∀ i j, i < j → j < N → cs.length (zs i) ≤ cs.length (zs j) ∧ (zs i = zs j → lt (Cs i) (Cs j))

end Defs

end P1OD3

namespace P1O2A

open F1 F16 P1OD3

attribute [local instance] F16.CPFVtx.linearOrder

open Classical in
/-- for every listing of the facets `(z, C)` of `X` by the length of `z` and then by `lt`, the faces of
`(z, C)` in no earlier facet are those whose label set contains `t(z, C)`. -/
def PROP36A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (b : Bool) (Γ : Finset (Finset (B →₀ ℝ)))
    (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop),
    Γ ⊆ gammaC χ → Γ.Nonempty → (∀ f ∈ Γ, ∀ g, g ⊆ f → g ∈ Γ) →
    ((∀ C, ¬ lt C C) ∧ (∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃) ∧
      (∀ C ∈ Γ, ∀ C' ∈ Γ, C.card = Fintype.card B → C'.card = Fintype.card B → C ≠ C' → lt C C' ∨ lt C' C)) →

    (∀ f ∈ Γ, ∃! C, (C ∈ Γ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
      ∀ a ∈ C, a ∉ f → wallSign cs (yM χ b) C a = 1) →
    (∀ f ∈ Γ, ∀ C ∈ Γ, C.card = Fintype.card B → f ⊆ C → (∀ a ∈ C, a ∉ f → wallSign cs (yM χ b) C a = 1) →
      (↑((C \ f).image (wallR cs (yM χ b) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ b) f) →

    (∀ C ∈ Γ, C.card = Fintype.card B → ∀ a ∈ C, wallSign cs (yM χ b) C a = -1 →
      ∃ C' ∈ Γ, C'.card = Fintype.card B ∧ lt C' C ∧ C.erase a ⊂ C') →
    ∀ (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ)) (zs : ℕ → W), IsSheetList cs Γ lt N Cs zs →
      ∀ i < N, ∀ f, f ⊆ Cs i →
        ((∀ j < i, ¬ faceX cs (yM χ b) f (zs i) ⊆ faceX cs (yM χ b) (Cs j) (zs j)) ↔
          tY cs (yM χ b) (zs i) (Cs i) ⊆ f)

/-- **Lemma 3.5 (i) of the earlier paper on shellings** with the reflection, a named hypothesis: for a positive root `r` there is `t = t_r ∈ W` that
fixes every vector orthogonal to `r`, and `z r < 0` implies `ℓ(z t_r) < ℓ(z)`. -/
def L35I : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (r : B →₀ ℝ), r ∈ positiveRoots cs → ∃ t : W,
      (∀ v, F16.CoxeterMatrix.geometricForm M r v = 0 → CoxeterSystem.geometricRepresentation cs t v = v) ∧
      ∀ z : W, IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z r) → cs.length (z * t) < cs.length z

/-- **Lemma 3.5 (ii) of the earlier paper on shellings**, a named hypothesis: if `z Φ^{y,+}_f ⊆ Φ⁺`, then `ℓ(z) < ℓ(z g)` for every `g ≠ 1` of the
pointwise stabiliser `W^y_f` of `y(f)`. -/
def L35II : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (b : Bool) (f : Finset (B →₀ ℝ)) (z : W),
    (∀ r ∈ PhiY cs (yM χ b) f, CoxeterSystem.geometricRepresentation cs z r ∈ positiveRoots cs) →
      ∀ g ∈ WY cs (yM χ b) f, g ≠ 1 → cs.length z < cs.length (z * g)

/-- The wall root `r^y_C(a)` (Section 3, for the map `y`), a named hypothesis: for a cluster `C` and `a ∈ C`, the chosen
`wallR` is a positive root orthogonal to `y(a')` for every `a' ∈ C`, `a' ≠ a`. -/
def WALLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (b : Bool) (C : Finset (B →₀ ℝ)), C ∈ gammaC χ → C.card = Fintype.card B → ∀ a ∈ C,
      wallR cs (yM χ b) C a ∈ positiveRoots cs ∧
      ∀ a' ∈ C, a' ≠ a → F16.CoxeterMatrix.geometricForm M (wallR cs (yM χ b) C a) (yM χ b a') = 0

def POSY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (b : Bool) (f : Finset (B →₀ ℝ)), ∀ r ∈ PhiY cs (yM χ b) f,
      ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ), (↑s : Set (B →₀ ℝ)) ⊆ PiY cs (yM χ b) f ∧ (∀ x ∈ s, 0 ≤ c x) ∧
        r = ∑ x ∈ s, c x • x

def DICH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (r : B →₀ ℝ) (z : W), r ∈ positiveRoots cs →
      (CoxeterSystem.geometricRepresentation cs z r ∈ positiveRoots cs ↔
        ¬ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z r))

section Proof

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem root_image (cs : CoxeterSystem M W) (z : W) {r : B →₀ ℝ} (hr : r ∈ roots cs) :
    CoxeterSystem.geometricRepresentation cs z r ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hr
  refine ⟨z * u, i, ?_⟩
  rw [map_mul]
  rfl

theorem geo_inv (cs : CoxeterSystem M W) (k : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs k⁻¹ (CoxeterSystem.geometricRepresentation cs k x) = x := by
  show (CoxeterSystem.geometricRepresentation cs k⁻¹ * CoxeterSystem.geometricRepresentation cs k) x = x
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

theorem wallSign_cases' {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) :
    wallSign cs y C k = 1 ∨ wallSign cs y C k = -1 := by
  unfold wallSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

open Classical in
theorem mem_tY (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (z : W) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) :
    a ∈ tY cs y z C ↔ a ∈ C ∧ (wallSign cs y C a = -1 ∨
      IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs y C a))) := by
  unfold tY
  rw [Finset.mem_filter]

open Classical in
theorem mem_WY [Finite W] (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f : Finset (B →₀ ℝ)) (g : W) :
    g ∈ WY cs y f ↔ ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs g (y a) = y a := by
  unfold WY
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
theorem faceX_sub_of (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f g : Finset (B →₀ ℝ)) (z z' : W)
    (hfg : f ⊆ g) (hp : ∀ x ∈ f, CoxeterSystem.geometricRepresentation cs z' (y x) =
      CoxeterSystem.geometricRepresentation cs z (y x)) : faceX cs y f z ⊆ faceX cs y g z' := by
  intro v hv
  unfold faceX at hv ⊢
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨x, hfg hx, by rw [hp x hx]⟩

open Classical in
theorem faceX_sub_inv (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ) (f g : Finset (B →₀ ℝ)) (z z' : W)
    (h : faceX cs y f z ⊆ faceX cs y g z') : f ⊆ g ∧ ∀ x ∈ f, CoxeterSystem.geometricRepresentation cs z' (y x) =
      CoxeterSystem.geometricRepresentation cs z (y x) := by
  have key : ∀ x ∈ f, x ∈ g ∧ CoxeterSystem.geometricRepresentation cs z' (y x) =
      CoxeterSystem.geometricRepresentation cs z (y x) := by
    intro x hx
    have hv : (⟨x, CoxeterSystem.geometricRepresentation cs z (y x)⟩ : CPFVtx B) ∈ faceX cs y g z' := by
      apply h
      unfold faceX
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    unfold faceX at hv
    obtain ⟨x', hx', he⟩ := Finset.mem_image.mp hv
    simp only [CPFVtx.mk.injEq] at he
    obtain ⟨rfl, h2⟩ := he
    exact ⟨hx', h2⟩
  exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

end Proof

theorem unitProof_PROP36A (h1 : L35I) (h2 : L35II) (hW : WALLY) (hP : POSY) (hD : DICH) : PROP36A := by
  intro B W _ _ M _ _ cs χ b Γ lt hΓ _ hdown hlt hH1 hH1w hH2 N Cs zs hL i hi f hf
  obtain ⟨hirr, htr, _⟩ := hlt
  have hCi := hL.1 i hi
  have hCg : Cs i ∈ gammaC χ := hΓ hCi.1
  constructor
  · -- a face that is in no earlier facet contains `t(z, C)`
    intro hnew a ha
    by_contra haf
    obtain ⟨haC, hsg | hneg⟩ := (mem_tY cs _ _ _ a).1 ha
    · obtain ⟨C', hC'Γ, hC'card, hltC, hss⟩ := hH2 (Cs i) hCi.1 hCi.2 a haC hsg
      obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 C' hC'Γ hC'card (zs i)
      have hji : j < i := by
        rcases lt_trichotomy j i with h | h | h
        · exact h
        · subst h
          rw [hCj] at hltC
          exact absurd hltC (hirr _)
        · have h3 := (hL.2.2.2 i j h hj).2 hzj.symm
          rw [hCj] at h3
          exact absurd (htr _ _ _ hltC h3) (hirr _)
      apply hnew j hji
      rw [hCj, hzj]
      refine faceX_sub_of cs _ f C' (zs i) (zs i) (fun x hx => hss.subset ?_) (fun _ _ => rfl)
      exact Finset.mem_erase.mpr ⟨fun h => haf (h ▸ hx), hf hx⟩
    · obtain ⟨hrp, horth⟩ := hW B W M cs χ b (Cs i) hCg hCi.2 a haC
      obtain ⟨t, htfix, htlen⟩ := h1 B W M cs _ hrp
      have hlen := htlen (zs i) hneg
      obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 (Cs i) hCi.1 hCi.2 (zs i * t)
      have hji : j < i := by
        rcases lt_trichotomy j i with h | h | h
        · exact h
        · subst h
          rw [← hzj] at hlen
          exact absurd hlen (lt_irrefl _)
        · have h3 := (hL.2.2.2 i j h hj).1
          rw [hzj] at h3
          omega
      apply hnew j hji
      rw [hCj, hzj]
      refine faceX_sub_of cs _ f (Cs i) (zs i) (zs i * t) hf (fun x hx => ?_)
      rw [map_mul]
      show CoxeterSystem.geometricRepresentation cs (zs i)
        (CoxeterSystem.geometricRepresentation cs t (yM χ b x)) = _
      rw [htfix _ (horth x (hf hx) (fun h => haf (h ▸ hx)))]
  · -- a face that contains `t(z, C)` is in no earlier facet
    intro ht j hj hsub
    have hji : j < N := lt_trans hj hi
    obtain ⟨hfC', hpts⟩ := faceX_sub_inv cs _ f (Cs j) (zs i) (zs j) hsub
    have hsg1 : ∀ a ∈ Cs i, a ∉ f → wallSign cs (yM χ b) (Cs i) a = 1 := by
      intro a ha haf
      rcases wallSign_cases' cs (yM χ b) (Cs i) a with h | h
      · exact h
      · exact absurd (ht ((mem_tY cs _ _ _ a).2 ⟨ha, Or.inl h⟩)) haf
    have hpos1 : ∀ a ∈ Cs i, a ∉ f →
        CoxeterSystem.geometricRepresentation cs (zs i) (wallR cs (yM χ b) (Cs i) a) ∈ positiveRoots cs := by
      intro a ha haf
      obtain ⟨hrp, _⟩ := hW B W M cs χ b (Cs i) hCg hCi.2 a ha
      exact (hD B W M cs _ (zs i) hrp).2 (fun hn => haf (ht ((mem_tY cs _ _ _ a).2 ⟨ha, Or.inr hn⟩)))
    have hfΓ : f ∈ Γ := hdown _ hCi.1 f hf
    have hwalls := hH1w f hfΓ (Cs i) hCi.1 hCi.2 hf hsg1
    have hkeep : ∀ r ∈ PhiY cs (yM χ b) f, CoxeterSystem.geometricRepresentation cs (zs i) r ∈ positiveRoots cs := by
      intro r hr
      obtain ⟨s, c, hs, hc, hrs⟩ := hP B W M cs χ b f r hr
      have hterm : ∀ x ∈ s, CoxeterSystem.geometricRepresentation cs (zs i) x ∈ positiveRoots cs := by
        intro x hx
        have hx' : x ∈ (↑((Cs i \ f).image (wallR cs (yM χ b) (Cs i))) : Set (B →₀ ℝ)) := hwalls ▸ hs hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
        obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.mp hk
        exact hpos1 k hkC hkf
      refine ⟨root_image cs (zs i) hr.1.1, fun j => ?_⟩
      have happ : ∀ v : B →₀ ℝ, v j = Finsupp.applyAddHom j v := fun v => rfl
      rw [hrs, map_sum, happ, map_sum]
      apply Finset.sum_nonneg
      intro x hx
      rw [← happ, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hc x hx) ((hterm x hx).2 j)
    by_cases hz : zs j = zs i
    · -- the same sheet: `C` is the first cluster of `Γ` over `f`, and `C_j` comes before it
      have hltji : lt (Cs j) (Cs i) := (hL.2.2.2 j i hj hi).2 hz
      have hCj := hL.1 j hji
      classical
      obtain ⟨D0, hD0P, hD0min⟩ := Finset.exists_min_image
        (Γ.filter fun D => D.card = Fintype.card B ∧ f ⊆ D)
        (fun D => ((Γ.filter fun D' => D'.card = Fintype.card B ∧ f ⊆ D').filter fun D' => lt D' D).card)
        ⟨Cs i, Finset.mem_filter.mpr ⟨hCi.1, hCi.2, hf⟩⟩
      have hnolt : ∀ D' ∈ Γ.filter (fun D => D.card = Fintype.card B ∧ f ⊆ D), ¬ lt D' D0 := by
        intro D' hD'P hlt'
        have hsubs : ((Γ.filter fun D => D.card = Fintype.card B ∧ f ⊆ D).filter fun D'' => lt D'' D') ⊆
            ((Γ.filter fun D => D.card = Fintype.card B ∧ f ⊆ D).filter fun D'' => lt D'' D0) := by
          intro x hx
          obtain ⟨hxP, hx'⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxP, htr _ _ _ hx' hlt'⟩
        have hss : ((Γ.filter fun D => D.card = Fintype.card B ∧ f ⊆ D).filter fun D'' => lt D'' D') ⊂
            ((Γ.filter fun D => D.card = Fintype.card B ∧ f ⊆ D).filter fun D'' => lt D'' D0) :=
          (Finset.ssubset_iff_of_subset hsubs).2
            ⟨D', Finset.mem_filter.mpr ⟨hD'P, hlt'⟩, fun h => hirr D' (Finset.mem_filter.mp h).2⟩
        have hc1 := Finset.card_lt_card hss
        have hc2 := hD0min D' hD'P
        omega
      obtain ⟨hD0Γ, hD0card, hfD0⟩ := Finset.mem_filter.mp hD0P
      have hsgD0 : ∀ a ∈ D0, a ∉ f → wallSign cs (yM χ b) D0 a = 1 := by
        intro a ha haf
        rcases wallSign_cases' cs (yM χ b) D0 a with h | h
        · exact h
        · obtain ⟨C3, hC3Γ, hC3card, hlt3, hss3⟩ := hH2 D0 hD0Γ hD0card a ha h
          exact absurd hlt3 (hnolt C3 (Finset.mem_filter.mpr ⟨hC3Γ, hC3card, fun x hx =>
            hss3.subset (Finset.mem_erase.mpr ⟨fun h' => haf (h' ▸ hx), hfD0 hx⟩)⟩))
      have hD0C : D0 = Cs i :=
        (hH1 f hfΓ).unique ⟨⟨hD0Γ, hD0card⟩, hfD0, hsgD0⟩ ⟨⟨hCi.1, hCi.2⟩, hf, hsg1⟩
      rw [hD0C] at hnolt
      exact hnolt (Cs j) (Finset.mem_filter.mpr ⟨hCj.1, hCj.2, hfC'⟩) hltji
    · -- another sheet: `z⁻¹ z_j` fixes `y(f)`, so `ℓ(z) < ℓ(z_j)` by Lemma 3.5 (ii)
      have hg : (zs i)⁻¹ * zs j ∈ WY cs (yM χ b) f := by
        rw [mem_WY]
        intro x hx
        rw [map_mul]
        show CoxeterSystem.geometricRepresentation cs (zs i)⁻¹
          (CoxeterSystem.geometricRepresentation cs (zs j) (yM χ b x)) = _
        rw [hpts x hx, geo_inv]
      have hg1 : (zs i)⁻¹ * zs j ≠ 1 := by
        intro h
        have h4 := mul_inv_cancel_left (zs i) (zs j)
        rw [h, mul_one] at h4
        exact hz h4.symm
      have hlt2 := h2 B W M cs χ b f (zs i) hkeep _ hg hg1
      rw [mul_inv_cancel_left] at hlt2
      have h3 := (hL.2.2.2 j i hj hi).1
      omega

end P1O2A
