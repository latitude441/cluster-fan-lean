/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Qgflats

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LINKFORM

open F1 F16 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The facets of `X = CPF(W)`: the faces of dimension `n - 1`. -/
noncomputable def top (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Finset (Finset (CPFVtx B)) :=
  F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)

/-- An orientation of the cluster sphere: an integral top cycle with the values `1` and `-1`. -/
def IsOri (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  IsTopCycle χ o ∧ ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1

/-- The form of the link map, `B(φ, ψ) = <φ, Φ ψ>`. -/
noncomputable def form (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (φ ψ : Finset (CPFVtx B) → ℤ) : ℤ :=
  ∑ s ∈ top cs χ, φ s * P6THAW.Phi χ o ψ s

/-- The transposed link map: `(Φ^T ψ)(s) = <ψ, Φ e_s>`, `e_s` the dual basis cochain of the facet `s`. -/
noncomputable def PhiT (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (ψ : Finset (CPFVtx B) → ℤ)
    (s : Finset (CPFVtx B)) : ℤ :=
  form χ o ψ (fun t => if t = s then 1 else 0)

/-- Transport along a vertex map `g`, with the orientation sign: the value at `s` is the sum of `± c(t)` over the facets `t`
with `g(t) = s`. On chains this is `g_*`; on cochains and for an isomorphism `g` it is `φ ↦ φ ∘ g⁻¹`. -/
noncomputable def push (χ : Bicolouring cs) (g : CPFVtx B → CPFVtx B) (c : Finset (CPFVtx B) → ℤ)
    (s : Finset (CPFVtx B)) : ℤ :=
  ∑ t ∈ (top cs χ).filter (fun t => t.image g = s), P6THAW.vsign g t * c t

/-- Transport back along `g`: on cochains `g^* φ = φ ∘ g`; on chains and for an isomorphism `g` it is `(g⁻¹)_*`. -/
noncomputable def pull (g : CPFVtx B → CPFVtx B) (c : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  P6THAW.vsign g s * c (s.image g)

/-- `φ` is a coboundary on the facets. -/
def IsCob (χ : Bicolouring cs) (φ : Finset (CPFVtx B) → ℤ) : Prop :=
  ∃ η : Finset (CPFVtx B) → ℤ, ∀ s ∈ top cs χ, φ s = P6THAW.cob η s

/-- `c` is a top cycle. -/
def IsCyc (χ : Bicolouring cs) (c : Finset (CPFVtx B) → ℤ) : Prop :=
  F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0

/-- `ε_a = -1` for a label in one of the last two columns `h`, `h + 1`, and `1` otherwise. -/
noncomputable def epsC (χ : Bicolouring cs) (a : B →₀ ℝ) : ℝ := if χ.order ≤ col χ a then -1 else 1

/-- `ι(a, y) = (a, -y)`. -/
noncomputable def iota (v : CPFVtx B) : CPFVtx B := ⟨v.root, -v.pt⟩

end Defs

section Statement

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def RotationLaw (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, beta χ b (Rphi χ a) = epsC χ a * beta χ a b) ∧
  (∀ s ∈ top cs χ, ∀ t ∈ top cs χ, t.image (Rx χ) ∈ top cs χ ∧
    (QGFlats.Joined χ s t ↔ QGFlats.Joined χ (t.image (Rx χ)) s) ∧
    (QGFlats.Joined χ (s.image (Rx χ)) (t.image (Rx χ)) ↔ QGFlats.Joined χ s t)) ∧
  ∀ D ∈ clusters χ, D.image (Rphi χ) ∈ clusters χ ∧
    ∃ u : W, (∀ u' : W, (∀ a ∈ D, CoxeterSystem.geometricRepresentation cs u' (lpt χ (Rphi χ a)) = epsC χ a • lpt χ a) ↔ u' = u) ∧
      ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ ρ' : W, Partner χ (D.image (Rphi χ)) C ρ' ↔ ρ' = u⁻¹ * ρ⁻¹

def FormRotation (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  (∀ φ ψ, form χ o φ ψ = (-1) ^ Fintype.card B * form χ o (push χ (Rx χ) ψ) φ) ∧
  (∀ φ ψ, form χ o (push χ (Rx χ) φ) (push χ (Rx χ) ψ) = form χ o φ ψ) ∧
  (∀ ψ, ∀ s ∈ top cs χ, P6THAW.Phi χ o (push χ (Rx χ) ψ) s = push χ (Rx χ) (P6THAW.Phi χ o ψ) s) ∧
  -- `push R` and `pull R` are inverse to each other on the facets
  (∀ c, ∀ s ∈ top cs χ, pull (Rx χ) (push χ (Rx χ) c) s = c s ∧ push χ (Rx χ) (pull (Rx χ) c) s = c s) ∧
  -- the transposed map
  (∀ φ ψ, form χ o ψ φ = ∑ s ∈ top cs χ, φ s * PhiT χ o ψ s) ∧
  (∀ ψ, ∀ s ∈ top cs χ, PhiT χ o ψ s = (-1) ^ Fintype.card B * pull (Rx χ) (P6THAW.Phi χ o ψ) s) ∧
  (∀ ψ, ∀ s ∈ top cs χ, push χ (Rx χ) (PhiT χ o ψ) s = (-1) ^ Fintype.card B * P6THAW.Phi χ o ψ s) ∧
  (∀ ψ, IsCyc χ (PhiT χ o ψ)) ∧ (∀ ψ, (∀ s ∈ top cs χ, PhiT χ o ψ s = 0) ↔ IsCob χ ψ) ∧
  ∀ c, IsCyc χ c → ∃ ψ, ∀ s ∈ top cs χ, c s = PhiT χ o ψ s

/-- the form `B(φ, T ψ)` is symmetric, its radical is the group of coboundaries, each integral
functional that is zero on the coboundaries is `B(·, T ψ)` for some `ψ`, and the form is `W`-invariant. -/
def SymmetricForm (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (T : CPFVtx B → CPFVtx B) : Prop :=
  (∀ φ ψ, form χ o φ (push χ T ψ) = form χ o ψ (push χ T φ)) ∧
  (∀ φ, (∀ ψ, form χ o φ (push χ T ψ) = 0) ↔ IsCob χ φ) ∧
  (∀ l : (top cs χ → ℤ) →ₗ[ℤ] ℤ, (∀ η : Finset (CPFVtx B) → ℤ, l (fun s => P6THAW.cob η s.1) = 0) →
    ∃ ψ, ∀ φ : Finset (CPFVtx B) → ℤ, l (fun s => φ s.1) = form χ o φ (push χ T ψ)) ∧
  ∀ (u : W) (φ ψ : Finset (CPFVtx B) → ℤ),
    form χ o (push χ (act cs u) φ) (push χ T (push χ (act cs u) ψ)) = form χ o φ (push χ T ψ)

/-- the clusters, the columns, the rotation, the complex and `β` for the other colouring. -/
def OtherColouring (χ : Bicolouring cs) : Prop :=
  let χ' := QGFan.op χ
  (clusters χ' = clusters χ ∧ ∀ a, lpt χ' a = -lpt χ a) ∧
  (∀ a ∈ aPos cs, col χ a ≤ χ.order + 1 ∧ col χ' a = χ.order + 1 - col χ a ∧ Rphi χ' (Rphi χ a) = a) ∧
  (∀ v : CPFVtx B, iota (iota v) = v) ∧ (∀ s, s ∈ cpf cs χ ↔ s.image iota ∈ cpf cs χ') ∧
  (∀ C (z : W), (cfacet χ C z).image iota = cfacet χ' C z) ∧
  (∀ v ∈ verts (cpf cs χ), iota (Fx χ Refl.S v) = Fx χ' Refl.SR (iota v) ∧
    iota (Fx χ Refl.SR v) = Fx χ' Refl.S (iota v) ∧ Rx χ' (iota (Rx χ v)) = iota v) ∧
  (∀ o, IsOri χ' o ↔ IsOri χ o) ∧
  (∀ a : B → B →₀ ℝ, (Matrix.of fun i j => lpt χ' (a j) i).det = (-1) ^ Fintype.card B * (Matrix.of fun i j => lpt χ (a j) i).det) ∧
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, beta χ' b a = beta χ a b) ∧
  (∀ s ∈ top cs χ, ∀ t ∈ top cs χ, QGFlats.Joined χ s t ↔ QGFlats.Joined χ' (t.image iota) (s.image iota)) ∧
  ∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ ↔ Partner χ' D C ρ⁻¹

/-- the two link maps, for each orientation `o` for `χ` and each orientation `o'` for the other colouring. -/
def LinkMaps (χ : Bicolouring cs) (o o' : Finset (B →₀ ℝ) → ℤ) : Prop :=
  let χ' := QGFan.op χ
  (∀ φ ψ, form χ' o' φ ψ = form χ o (pull iota ψ) (pull iota φ)) ∧
  (∀ φ, ∀ s ∈ top cs χ', P6THAW.Phi χ' o' φ s = push χ iota (PhiT χ o (pull iota φ)) s) ∧
  ∀ φ, ∀ s ∈ top cs χ',
    P6THAW.Phi χ' o' φ s = (-1) ^ Fintype.card B * push χ iota (pull (Rx χ) (P6THAW.Phi χ o (pull iota φ))) s

end Statement

def UNIT_LINKFORM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
      RotationLaw χ ∧ OtherColouring χ ∧ (∃ o, IsOri χ o) ∧
      ∀ o, IsOri χ o → FormRotation χ o ∧
        (∀ T : CPFVtx B → CPFVtx B, (T = Fx χ Refl.SR ∨ ∃ k : ℕ, T = (Rx χ)^[k] ∘ Fx χ Refl.S) → SymmetricForm χ o T) ∧
        ∀ o', IsOri (QGFan.op χ) o' → LinkMaps χ o o'

section Core

open P6DIHLINK QGFan
open private invSign from Library.Steps.P6dihgen

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ χ' χ'' : Bicolouring cs}

/-- The coefficient of the oriented facet `o[C, z]` at the sorted facet `(C, z)`. -/
noncomputable def om (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  if h : ∃ p : Finset (B →₀ ℝ) × W, p.1 ∈ clusters χ ∧ cfacet χ p.1 p.2 = s then
    o h.choose.1 * osign χ h.choose.1 h.choose.2 else 0

theorem om_at (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (z : W) :
    om χ o (cfacet χ C z) = o C * osign χ C z := by
  have h : ∃ p : Finset (B →₀ ℝ) × W, p.1 ∈ clusters χ ∧ cfacet χ p.1 p.2 = cfacet χ C z := ⟨(C, z), hC, rfl⟩
  unfold om
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := cfacet_inj hirr h1 h2
  rw [e1, e2]

noncomputable def jj (χ : Bicolouring cs) (s t : Finset (CPFVtx B)) : ℤ := if P6S1.joined χ s t then 1 else 0

theorem jj_congr {s t s' t' : Finset (CPFVtx B)} (h : P6S1.joined χ s t ↔ P6S1.joined χ' s' t') : jj χ s t = jj χ' s' t' := by
  unfold jj
  by_cases h1 : P6S1.joined χ s t
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]

/-- The matrix of the link map. -/
theorem phi_ker (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ) (φ : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)}
    (hs : s ∈ top cs χ) : P6THAW.Phi χ o φ s = ∑ t ∈ top cs χ, om χ o s * om χ o t * jj χ s t * φ t := by
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
  have him : top cs χ = (clusters χ ×ˢ (Finset.univ : Finset W)).image (fun p => cfacet χ p.1 p.2) := by
    ext t
    constructor
    · intro ht
      obtain ⟨D, hD, z, rfl⟩ := top_cfacet ht
      exact Finset.mem_image.2 ⟨(D, z), Finset.mem_product.2 ⟨hD, Finset.mem_univ _⟩, rfl⟩
    · intro ht
      obtain ⟨⟨D, z⟩, hp, rfl⟩ := Finset.mem_image.1 ht
      exact cfacet_mem_top (Finset.mem_product.1 hp).1 z
  rw [him, Finset.sum_image (by
    rintro ⟨D, z⟩ hp ⟨D', z'⟩ _ h
    obtain ⟨a, b⟩ := cfacet_inj hirr (Finset.mem_product.1 hp).1 h
    exact Prod.ext a b), Finset.sum_product]
  unfold P6THAW.Phi
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
  rw [lk_at hirr o hC hD, om_at hirr o hC, om_at hirr o hD]
  unfold jj
  simp only [bridge]
  split_ifs <;> ring

theorem form_ker (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ) (φ ψ : Finset (CPFVtx B) → ℤ) :
    form χ o φ ψ = ∑ s ∈ top cs χ, ∑ t ∈ top cs χ, φ s * om χ o s * (om χ o t * ψ t) * jj χ s t := by
  unfold form
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [phi_ker hirr o ψ hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem vsq (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : P6THAW.vsign g s * P6THAW.vsign g s = 1 :=
  invSign_sq g s

/-- `g` is an isomorphism on the facets, and it carries the orientation `o` to `d o'`. -/
structure Iso (χ χ' : Bicolouring cs) (o o' : Finset (B →₀ ℝ) → ℤ) (g : CPFVtx B → CPFVtx B) (d : ℤ) : Prop where
  map : ∀ s ∈ top cs χ, s.image g ∈ top cs χ'
  sur : ∀ t ∈ top cs χ', ∃ s ∈ top cs χ, s.image g = t
  inj : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, s.image g = t.image g → s = t
  deg : ∀ s ∈ top cs χ, P6THAW.vsign g s * om χ o s = d * om χ' o' (s.image g)
  unit : d * d = 1

variable {o o' o'' : Finset (B →₀ ℝ) → ℤ} {g f : CPFVtx B → CPFVtx B} {d e : ℤ}

theorem Iso.key (h : Iso χ χ' o o' g d) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    om χ' o' (s.image g) * P6THAW.vsign g s = d * om χ o s := by
  have h1 := h.deg s hs
  have h2 := h.unit
  have h3 := vsq g s
  linear_combination (-(d * P6THAW.vsign g s)) * h1 - om χ' o' (s.image g) * P6THAW.vsign g s * h2 + d * om χ o s * h3

theorem Iso.push_at (h : Iso χ χ' o o' g d) (c : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    push χ g c (s.image g) = P6THAW.vsign g s * c s := by
  unfold push
  have : (top cs χ).filter (fun t => t.image g = s.image g) = {s} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ht => h.inj t ht.1 s hs ht.2, fun ht => by subst ht; exact ⟨hs, rfl⟩⟩
  rw [this, Finset.sum_singleton]

theorem Iso.sum_re (h : Iso χ χ' o o' g d) (F : Finset (CPFVtx B) → ℤ) :
    ∑ t ∈ top cs χ', F t = ∑ s ∈ top cs χ, F (s.image g) := by
  refine (Finset.sum_bij (fun s _ => s.image g) h.map (fun s hs t ht => h.inj s hs t ht) (fun t ht => ?_) fun _ _ => rfl).symm
  obtain ⟨s, hs, he⟩ := h.sur t ht
  exact ⟨s, hs, he⟩

theorem Iso.pull_push (h : Iso χ χ' o o' g d) (c : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    pull g (push χ g c) s = c s := by
  unfold pull
  rw [h.push_at c hs, ← mul_assoc, vsq, one_mul]

theorem Iso.push_pull (h : Iso χ χ' o o' g d) (c : Finset (CPFVtx B) → ℤ) {t : Finset (CPFVtx B)} (ht : t ∈ top cs χ') :
    push χ g (pull g c) t = c t := by
  obtain ⟨s, hs, rfl⟩ := h.sur t ht
  rw [h.push_at _ hs]
  unfold pull
  rw [← mul_assoc, vsq, one_mul]

theorem Iso.form_right (hirr : IsIrreducible M) (h : Iso χ χ o o g d) (φ ψ : Finset (CPFVtx B) → ℤ) :
    form χ o φ (push χ g ψ) = d * ∑ s ∈ top cs χ, ∑ t ∈ top cs χ, φ s * om χ o s * (om χ o t * ψ t) * jj χ s (t.image g) := by
  rw [form_ker hirr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h.sum_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h.push_at ψ ht]
  linear_combination φ s * om χ o s * ψ t * jj χ s (t.image g) * h.key ht

theorem Iso.form_left (hirr : IsIrreducible M) (h : Iso χ χ o o g d) (φ ψ : Finset (CPFVtx B) → ℤ) :
    form χ o (push χ g φ) ψ = d * ∑ s ∈ top cs χ, ∑ t ∈ top cs χ, φ s * om χ o s * (om χ o t * ψ t) * jj χ (s.image g) t := by
  rw [form_ker hirr, h.sum_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h.push_at φ hs]
  linear_combination φ s * (om χ o t * ψ t) * jj χ (s.image g) t * h.key hs

/-- A map that keeps the joined relation commutes with the link map. -/
theorem Iso.phi_comm (hirr : IsIrreducible M) (h : Iso χ χ' o o' g d)
    (hJ : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, P6S1.joined χ' (s.image g) (t.image g) ↔ P6S1.joined χ s t)
    (ψ : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    P6THAW.Phi χ' o' (push χ g ψ) (s.image g) = P6THAW.vsign g s * P6THAW.Phi χ o ψ s := by
  rw [phi_ker hirr o' _ (h.map s hs), phi_ker hirr o _ hs, h.sum_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h.push_at ψ ht, jj_congr (hJ s hs t ht)]
  linear_combination om χ' o' (s.image g) * jj χ s t * ψ t * h.key ht - jj χ s t * ψ t * om χ o t * h.deg s hs

theorem Iso.phi_comm' (hirr : IsIrreducible M) (h : Iso χ χ o o g d)
    (hJ : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, P6S1.joined χ (s.image g) (t.image g) ↔ P6S1.joined χ s t)
    (ψ : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    P6THAW.Phi χ o (push χ g ψ) s = push χ g (P6THAW.Phi χ o ψ) s := by
  obtain ⟨t, ht, rfl⟩ := h.sur s hs
  rw [h.phi_comm hirr hJ ψ ht, h.push_at _ ht]

theorem Iso.form_inv (hirr : IsIrreducible M) (h : Iso χ χ o o g d)
    (hJ : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, P6S1.joined χ (s.image g) (t.image g) ↔ P6S1.joined χ s t)
    (φ ψ : Finset (CPFVtx B) → ℤ) : form χ o (push χ g φ) (push χ g ψ) = form χ o φ ψ := by
  unfold form
  rw [h.sum_re]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h.phi_comm hirr hJ ψ hs, h.push_at φ hs]
  linear_combination φ s * P6THAW.Phi χ o ψ s * vsq g s

theorem face_verts {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) : s ⊆ verts (cpf cs χ) :=
  F16.cpf_face_subset_verts cs χ s (F1.Glue.mem_faces_iff.mp hs).1

theorem vsign_congr {s : Finset (CPFVtx B)} (h : ∀ v ∈ s, g v = f v) : P6THAW.vsign g s = P6THAW.vsign f s :=
  invSign_congr fun v hv => h v hv

theorem Iso.congr (h : Iso χ χ' o o' g d) (hgf : ∀ v ∈ verts (cpf cs χ), g v = f v) : Iso χ χ' o o' f d := by
  have h1 : ∀ s ∈ top cs χ, s.image g = s.image f := fun s hs => Finset.image_congr fun v hv => hgf v (face_verts hs hv)
  refine ⟨fun s hs => h1 s hs ▸ h.map s hs, fun t ht => ?_, fun s hs t ht hst => ?_, fun s hs => ?_, h.unit⟩
  · obtain ⟨s, hs, he⟩ := h.sur t ht
    exact ⟨s, hs, (h1 s hs).symm.trans he⟩
  · exact h.inj s hs t ht (by rw [h1 s hs, h1 t ht, hst])
  · rw [← h1 s hs, ← vsign_congr fun v hv => hgf v (face_verts hs hv)]
    exact h.deg s hs

theorem Iso.comp (hf : Iso χ χ' o o' f d) (hg : Iso χ' χ'' o' o'' g e)
    (h1 : ∀ s ∈ top cs χ, Set.InjOn f s) (h2 : ∀ s ∈ top cs χ', Set.InjOn g s) : Iso χ χ'' o o'' (g ∘ f) (d * e) := by
  have hi : ∀ s : Finset (CPFVtx B), s.image (g ∘ f) = (s.image f).image g := fun s => Finset.image_image.symm
  refine ⟨fun s hs => ?_, fun t ht => ?_, fun s hs t ht hst => ?_, fun s hs => ?_, ?_⟩
  · rw [hi]; exact hg.map _ (hf.map s hs)
  · obtain ⟨t', ht', rfl⟩ := hg.sur t ht
    obtain ⟨s, hs, rfl⟩ := hf.sur t' ht'
    exact ⟨s, hs, hi s⟩
  · rw [hi, hi] at hst
    exact hf.inj s hs t ht (hg.inj _ (hf.map s hs) _ (hf.map t ht) hst)
  · have h3 : P6THAW.vsign (g ∘ f) s = P6THAW.vsign f s * P6THAW.vsign g (s.image f) := invSign_comp (h1 s hs) (h2 _ (hf.map s hs))
    rw [h3, hi]
    linear_combination P6THAW.vsign g (s.image f) * hf.deg s hs + d * hg.deg _ (hf.map s hs)
  · linear_combination e * e * hf.unit + hg.unit

end Core

section Maps

attribute [local instance] P6V.rootOrder

open P6DIHLINK QGFan
open private invSign reflColour clusterOrientation dsign listedMatrix from Library.Steps.P6dihgen
open private cluster_labels terminal_iff column_data from Library.Steps.P6dom

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o o' : Finset (B →₀ ℝ) → ℤ}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem vtx_ext {a b : CPFVtx B} (h1 : a.root = b.root) (h2 : a.pt = b.pt) : a = b := by
  cases a; cases b
  simp only at h1 h2
  rw [h1, h2]

theorem fx_amb (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : F16.Refl) :
    F18.IsSimpAut (cpf cs χ) (Fx χ F) ∧
      (∀ u : W, ∀ v ∈ verts (cpf cs χ), Fx χ F (act cs u v) = act cs u (Fx χ F v)) ∧
      ∀ v ∈ verts (cpf cs χ), Fx χ F (Fx χ F v) = v := by
  cases F
  · exact F44.JvS.jvS_amb cs hirr χ
  · exact F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)

theorem fx_verts (hirr : IsIrreducible M) (F : F16.Refl) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Fx χ F v ∈ verts (cpf cs χ) := (fx_amb hirr χ F).1.1.1 hv

theorem rx_verts {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : Rx χ v ∈ verts (cpf cs χ) := F47.OptApi.rx_mem_verts cs χ hv

/-- `R = S ∘ SR` on the vertices. -/
theorem rx_split (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Fx χ Refl.S (Fx χ Refl.SR v) = Rx χ v := (fx_amb hirr χ Refl.S).2.2 _ (rx_verts hv)

theorem rsr (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Rx χ (Fx χ Refl.SR v) = Fx χ Refl.S v := by
  rw [← rx_split hirr (fx_verts hirr Refl.SR hv), (fx_amb hirr χ Refl.SR).2.2 _ hv]

/-- `R S R = S` on the vertices. -/
theorem r_s_r (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Rx χ (Fx χ Refl.S (Rx χ v)) = Fx χ Refl.S v := rsr hirr hv

theorem r_sr_s (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Rx χ (Fx χ Refl.SR (Fx χ Refl.S v)) = v := by
  rw [rsr hirr (fx_verts hirr Refl.S hv), (fx_amb hirr χ Refl.S).2.2 _ hv]

theorem iso_fx (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) (F : F16.Refl) :
    Iso χ χ o o (Fx χ F) (P6L43B.degF χ F) := by
  have hm : ∀ s ∈ top cs χ, s ∈ cpf cs χ := fun s hs => (F1.Glue.mem_faces_iff.mp hs).1
  refine ⟨fun s hs => fx_top hirr F hs, fun t ht => ⟨_, fx_top hirr F ht, fx_invol_face hirr F (hm t ht)⟩,
    fun s hs t ht h => ?_, fun s hs => ?_, P6DIHLINK.deg_sq F⟩
  · rw [← fx_invol_face hirr F (hm s hs), h, fx_invol_face hirr F (hm t ht)]
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
    obtain ⟨C', hC', w', h⟩ := top_cfacet (fx_top hirr F hs)
    rw [← h, om_at hirr o hC, om_at hirr o hC', mul_comm]
    exact fx_orientation hirr hn ho F hC hC' w w' h.symm

theorem fx_inj (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) : Set.InjOn (Fx χ F) s :=
  fx_injOn hirr F (F1.Glue.mem_faces_iff.mp hs).1

theorem iso_rx (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) :
    Iso χ χ o o (Rx χ) ((-1) ^ Fintype.card B) := by
  have h := ((iso_fx hirr hn ho Refl.SR).comp (iso_fx hirr hn ho Refl.S) (fun s hs => fx_inj hirr _ hs) (fun s hs => fx_inj hirr _ hs)).congr
    (fun v hv => rx_split hirr hv)
  rwa [mul_comm, P6DIHLINK.deg_mul hirr hn] at h

theorem rx_inj (hirr : IsIrreducible M) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) : Set.InjOn (Rx χ) s :=
  (rot_face (cs := cs) (χ := χ) hirr).2.1.mono (face_verts hs)

theorem iso_act (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ) (u : W) : Iso χ χ o o (act cs u) 1 := by
  refine ⟨fun s hs => ?_, fun t ht => ?_, fun s _ t _ h => Finset.image_injective (act_vertex_injective u) h, fun s hs => ?_, one_mul 1⟩
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
    rw [act_cfacet]; exact cfacet_mem_top hC _
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet ht
    exact ⟨cfacet χ C (u⁻¹ * w), cfacet_mem_top hC _, by rw [act_cfacet, mul_inv_cancel_left]⟩
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
    rw [act_cfacet, om_at hirr o hC, om_at hirr o hC, osign_act]
    change invSign _ _ * _ = 1 * (o C * (osign χ C w * invSign _ _))
    ring

theorem joined_iff (χ : Bicolouring cs) (s t : Finset (CPFVtx B)) : P6S1.joined χ s t ↔ QGFlats.Joined χ s t := by
  refine forall₂_congr fun v _ => forall₂_congr fun w _ => ?_
  rw [F16.Glue.geometricForm_comm]
  exact Iff.rfl

theorem joined_rx (hirr : IsIrreducible M) {s t : Finset (CPFVtx B)} (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) :
    P6S1.joined χ (t.image (Rx χ)) s ↔ P6S1.joined χ s t := by
  rw [joined_iff, joined_iff]
  exact rot_joined hirr (face_verts hs) (face_verts ht)

theorem joined_rr (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) {s t : Finset (CPFVtx B)}
    (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) :
    P6S1.joined χ (s.image (Rx χ)) (t.image (Rx χ)) ↔ P6S1.joined χ s t :=
  (joined_rx hirr ((iso_rx hirr hn ho).map t ht) hs).trans (joined_rx hirr hs ht)

theorem joined_fx (hirr : IsIrreducible M) {s t : Finset (CPFVtx B)} (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) :
    P6S1.joined χ (s.image (Fx χ Refl.S)) (t.image (Fx χ Refl.SR)) ↔ P6S1.joined χ s t := by
  obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
  obtain ⟨D, hD, z, rfl⟩ := top_cfacet ht
  obtain ⟨C', hC', w', h1⟩ := top_cfacet (fx_top hirr Refl.S hs)
  obtain ⟨D', hD', z', h2⟩ := top_cfacet (fx_top hirr Refl.SR ht)
  rw [← h1, ← h2, bridge, bridge]
  exact (joined_reflect_iff hirr hC hC' hD hD' h1.symm h2.symm).symm

theorem joined_act (u : W) (s t : Finset (CPFVtx B)) :
    P6S1.joined χ (s.image (act cs u)) (t.image (act cs u)) ↔ P6S1.joined χ s t := by
  unfold P6S1.joined
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun v _ => forall₂_congr fun w _ => ?_
  change G (σ u v.pt) (σ u w.pt) = _ ↔ _
  rw [F16.Glue.geometricForm_geometricRepresentation]
  rfl

/-- The facts about a reflection `T` that the symmetric form needs. -/
structure Good (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (T : CPFVtx B → CPFVtx B) : Prop where
  iso : ∃ d, Iso χ χ o o T d
  sym : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, P6S1.joined χ s (t.image T) ↔ P6S1.joined χ t (s.image T)
  comm : ∀ u : W, ∀ v ∈ verts (cpf cs χ), T (act cs u v) = act cs u (T v)
  inj : ∀ s ∈ top cs χ, Set.InjOn T s

theorem img {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) {f g k : CPFVtx B → CPFVtx B} (h : ∀ v ∈ verts (cpf cs χ), g (f v) = k v) :
    (s.image f).image g = s.image k := by
  rw [Finset.image_image]
  exact Finset.image_congr fun v hv => h v (face_verts hs hv)

theorem good_sr (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) : Good χ o (Fx χ Refl.SR) := by
  have hf := fun F => (iso_fx (χ := χ) hirr hn ho F).map
  refine ⟨⟨_, iso_fx hirr hn ho _⟩, fun s hs t ht => ?_, (fx_amb hirr χ _).2.1, fun s hs => fx_inj hirr _ hs⟩
  rw [← joined_rx hirr hs (hf _ t ht), img ht (fun v hv => rsr hirr hv), ← joined_fx hirr (hf _ t ht) hs,
    img (k := id) ht (fun v hv => (fx_amb hirr χ Refl.S).2.2 v hv), Finset.image_id]

theorem good_s (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) : Good χ o (Fx χ Refl.S) := by
  have hf := fun F => (iso_fx (χ := χ) hirr hn ho F).map
  refine ⟨⟨_, iso_fx hirr hn ho _⟩, fun s hs t ht => ?_, (fx_amb hirr χ _).2.1, fun s hs => fx_inj hirr _ hs⟩
  have e : ((t.image (Fx χ Refl.S)).image (Fx χ Refl.SR)).image (Rx χ) = t := by
    rw [Finset.image_image, Finset.image_image]
    exact (Finset.image_congr fun v hv => r_sr_s hirr (face_verts ht hv)).trans Finset.image_id
  rw [← joined_fx hirr hs (hf _ t ht), ← joined_rx hirr (hf _ s hs) (hf _ _ (hf _ t ht)), e]

theorem good_rot (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) (k : ℕ) :
    Good χ o ((Rx χ)^[k] ∘ Fx χ Refl.S) := by
  have hR := iso_rx (χ := χ) hirr hn ho
  have hS := iso_fx (χ := χ) hirr hn ho Refl.S
  have hv : ∀ (k : ℕ) {v : CPFVtx B}, v ∈ verts (cpf cs χ) → (Rx χ)^[k] (Fx χ Refl.S v) ∈ verts (cpf cs χ) := by
    intro k v hv
    induction k with
    | zero => exact fx_verts hirr _ hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact rx_verts ih
  induction k with
  | zero => exact good_s hirr hn ho
  | succ k ih =>
    have he : (Rx χ)^[k + 1] ∘ Fx χ Refl.S = Rx χ ∘ ((Rx χ)^[k] ∘ Fx χ Refl.S) := by
      rw [Function.iterate_succ']; rfl
    obtain ⟨d, hd⟩ := ih.iso
    have hi := hd.comp hR ih.inj (fun s hs => rx_inj hirr hs)
    rw [he]
    refine ⟨⟨_, hi⟩, fun s hs t ht => ?_, fun u v hv' => ?_, fun s hs => ?_⟩
    · obtain ⟨s', hs', rfl⟩ := hR.sur s hs
      have e1 : t.image (Rx χ ∘ ((Rx χ)^[k] ∘ Fx χ Refl.S)) = (t.image ((Rx χ)^[k] ∘ Fx χ Refl.S)).image (Rx χ) := Finset.image_image.symm
      have e2 : (s'.image (Rx χ)).image (Rx χ ∘ ((Rx χ)^[k] ∘ Fx χ Refl.S)) = s'.image ((Rx χ)^[k] ∘ Fx χ Refl.S) :=
        img hs' fun v hv => by
          rw [← he]
          change (Rx χ)^[k + 1] (Fx χ Refl.S (Rx χ v)) = (Rx χ)^[k] (Fx χ Refl.S v)
          rw [Function.iterate_succ_apply, r_s_r hirr hv]
      rw [e1, e2, joined_rr hirr hn ho hs' (hd.map t ht)]
      exact ih.sym s' hs' t ht
    · change Rx χ (((Rx χ)^[k] ∘ Fx χ Refl.S) (act cs u v)) = act cs u (Rx χ (((Rx χ)^[k] ∘ Fx χ Refl.S) v))
      rw [ih.comm u v hv']
      have hw : ((Rx χ)^[k] ∘ Fx χ Refl.S) v ∈ verts (cpf cs χ) := hv k hv'
      rw [← rx_split hirr hw, ← (fx_amb hirr χ Refl.S).2.1 u _ (fx_verts hirr _ hw), ← (fx_amb hirr χ Refl.SR).2.1 u _ hw]
      refine (rx_split hirr ?_).symm
      have h1 := ih.comm u v hv'
      have h2 : act cs u v ∈ verts (cpf cs χ) := by
        obtain ⟨a1, u0, a2⟩ := (F44.Vert.mem_verts_cpf cs χ v).mp hv'
        refine (F44.Vert.mem_verts_cpf cs χ _).mpr ⟨a1, u * u0, ?_⟩
        change σ u v.pt = _
        rw [a2, F16.Glue.geometricRepresentation_mul_apply]
        rfl
      rw [← h1]
      exact hv k h2
    · have h1 := rx_inj hirr (hd.map s hs)
      rw [Finset.coe_image] at h1
      exact h1.comp (ih.inj s hs) (Set.mapsTo_image _ _)

/-! ### The other colouring -/

theorem gamma_op (χ : Bicolouring cs) : gammaC (op χ) = gammaC χ := by
  ext s
  rw [F16.CpfApi.mem_gammaC_iff, F16.CpfApi.mem_gammaC_iff]
  refine and_congr_right fun hs => ?_
  refine forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun _ => ?_
  exact F49.OptColind.compat_swap cs χ (op χ) (fun _ => rfl) a (hs ha) b (hs hb)

theorem topCycle_op : IsTopCycle (op χ) o ↔ IsTopCycle χ o := by
  unfold IsTopCycle
  rw [gamma_op]

theorem ori_op (hirr : IsIrreducible M) : IsOri (op χ) o ↔ IsOri χ o := by
  unfold IsOri
  rw [topCycle_op, clusters_op hirr]

theorem iota_vtx (z : W) (a : B →₀ ℝ) : iota (vtx χ z a) = vtx (op χ) z a := by
  unfold iota vtx
  rw [lpt_op, map_neg]

theorem iota_inj : Function.Injective (iota : CPFVtx B → CPFVtx B) := by
  intro a b h
  have h1 : (iota a).root = (iota b).root := by rw [h]
  have h2 : (iota a).pt = (iota b).pt := by rw [h]
  exact vtx_ext h1 (neg_injective h2)

theorem iota_cfacet (C : Finset (B →₀ ℝ)) (z : W) : (cfacet χ C z).image iota = cfacet (op χ) C z := by
  unfold cfacet
  rw [Finset.image_image]
  exact Finset.image_congr fun a _ => iota_vtx z a

theorem osign_op (C : Finset (B →₀ ℝ)) (z : W) :
    osign (op χ) C z = osign χ C z * P6THAW.vsign iota (cfacet χ C z) := by
  change invSign (vtx (op χ) z) C = invSign (vtx χ z) C * invSign iota (C.image (vtx χ z))
  rw [← invSign_comp (vtx_inj z).injOn iota_inj.injOn]
  exact invSign_congr (fun _ _ => (iota_vtx z _).symm)

/-- Two orientations of the cluster sphere are equal up to one sign. -/
theorem ori_unique (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsOri χ o) (ho' : IsOri χ o') :
    ∃ e : ℤ, e * e = 1 ∧ ∀ C ∈ clusters χ, o' C = e * o C := by
  have hu : ∀ {o : Finset (B →₀ ℝ) → ℤ}, IsOri χ o → ∀ C ∈ clusters χ, o C * o C = 1 := fun h C hC => by
    rcases h.2 C hC with h | h <;> rw [h] <;> norm_num
  have key : ∀ C ∈ clusters χ, ∀ D ∈ clusters χ, o' C * o C = o' D * o D := by
    intro C hC D hD
    have h1 := orientation_connected hirr hn ho.1 hC hD
    have h2 := orientation_connected hirr hn ho'.1 hC hD
    unfold clusterOrientation at h1 h2
    rw [dif_pos (cluster_iff.mp hC).2, dif_pos (cluster_iff.mp hD).2] at h1 h2
    have a1 := invSign_sq (C.orderEmbOfFin (cluster_iff.mp hC).2) Finset.univ
    have a2 := dsign_sq (listedMatrix χ (C.orderEmbOfFin (cluster_iff.mp hC).2)).det
    have a3 := invSign_sq (D.orderEmbOfFin (cluster_iff.mp hD).2) Finset.univ
    have a4 := dsign_sq (listedMatrix χ (D.orderEmbOfFin (cluster_iff.mp hD).2)).det
    have h3 := congrArg₂ (· * ·) h2 h1
    generalize invSign (C.orderEmbOfFin (cluster_iff.mp hC).2) Finset.univ = i at *
    generalize dsign (listedMatrix χ (C.orderEmbOfFin (cluster_iff.mp hC).2)).det = j at *
    generalize invSign (D.orderEmbOfFin (cluster_iff.mp hD).2) Finset.univ = k at *
    generalize dsign (listedMatrix χ (D.orderEmbOfFin (cluster_iff.mp hD).2)).det = l at *
    linear_combination h3 - o' C * o C * j * j * a1 - o' C * o C * a2 + o' D * o D * l * l * a3 + o' D * o D * a4
  rcases (clusters χ).eq_empty_or_nonempty with h | ⟨C0, h0⟩
  · exact ⟨1, one_mul 1, fun C hC => by rw [h] at hC; exact absurd hC (Finset.notMem_empty C)⟩
  · refine ⟨o' C0 * o C0, ?_, fun C hC => ?_⟩
    · linear_combination o C0 * o C0 * hu ho' C0 h0 + hu ho C0 h0
    · rw [← key C hC C0 h0]
      linear_combination (-(o' C)) * hu ho C hC

theorem iso_iota (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsOri χ o) (ho' : IsOri (op χ) o') :
    ∃ e, Iso χ (op χ) o o' iota e := by
  obtain ⟨e, he, heC⟩ := ori_unique hirr hn ho ((ori_op hirr).1 ho')
  refine ⟨e, fun s hs => ?_, fun t ht => ?_, fun s _ t _ h => Finset.image_injective iota_inj h, fun s hs => ?_, he⟩
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
    rw [iota_cfacet]
    exact cfacet_mem_top (by rw [clusters_op hirr]; exact hC) _
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet ht
    exact ⟨cfacet χ C w, cfacet_mem_top (by rwa [clusters_op hirr] at hC) _, iota_cfacet C w⟩
  · obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
    rw [iota_cfacet, om_at hirr o hC, om_at hirr o' (by rw [clusters_op hirr]; exact hC), osign_op, heC C hC]
    linear_combination (-(P6THAW.vsign iota (cfacet χ C w) * (o C * osign χ C w))) * he

theorem joined_iota (hirr : IsIrreducible M) {s t : Finset (CPFVtx B)} (hs : s ⊆ verts (cpf cs χ)) (ht : t ⊆ verts (cpf cs χ)) :
    P6S1.joined (op χ) (t.image iota) (s.image iota) ↔ P6S1.joined χ s t := by
  have key : ∀ v ∈ s, ∀ w ∈ t, (G (iota w).pt (iota v).pt = beta (op χ) v.root w.root ↔ G v.pt w.pt = beta χ w.root v.root) := by
    intro v hv w hw
    have hva := ((F44.Vert.mem_verts_cpf cs χ v).mp (hs hv)).1
    have hwa := ((F44.Vert.mem_verts_cpf cs χ w).mp (ht hw)).1
    rw [beta_op hirr hva hwa]
    change G (-w.pt) (-v.pt) = _ ↔ _
    rw [G_nn, F16.Glue.geometricForm_comm]
  unfold P6S1.joined
  simp only [Finset.forall_mem_image]
  constructor
  · intro h v hv w hw
    exact (key v hv w hw).1 (h hw hv)
  · intro h w hw v hv
    exact (key v hv w hw).2 (h v hv w hw)

end Maps

section Proofs

open P6DIHLINK QGFan
open private reflColour from Library.Steps.P6dihgen
open private cluster_labels terminal_iff from Library.Steps.P6dom

attribute [local instance] P6V.rootOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs} {o o' : Finset (B →₀ ℝ) → ℤ}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem eps_eq (hirr : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : QGFan.eps χ a = epsC χ a := by
  unfold QGFan.eps epsC
  by_cases h : SUP1.Terminal χ a
  · rw [if_pos h, if_pos ((terminal_iff hirr ha).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((terminal_iff hirr ha).mpr h'))]

theorem partner_iff_joined {C D : Finset (B →₀ ℝ)} (z ρ : W) :
    QGFlats.Joined χ (cfacet χ C z) (cfacet χ D (z * ρ)) ↔ Partner χ C D ρ := by
  rw [← joined_iff, bridge, HXP6JUAux.joinedAt_iff_partner, inv_mul_cancel_left]

omit [DecidableEq B] in
theorem rotationLaw (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) : RotationLaw χ := by
  have hR := iso_rx (χ := χ) hirr hn ho
  refine ⟨fun a ha b hb => ?_, fun s hs t ht => ⟨hR.map t ht, ?_, ?_⟩, fun D hD => ?_⟩
  · rw [beta_rot hirr hb ha, eps_eq hirr ha]
  · rw [← joined_iff, ← joined_iff]; exact (joined_rx hirr hs ht).symm
  · rw [← joined_iff, ← joined_iff]; exact joined_rr hirr hn ho hs ht
  · have hD1 := cfacet_mem_top hD (1 : W)
    obtain ⟨E, hE, z, h⟩ := top_cfacet (hR.map _ hD1)
    have hED : D.image (Rphi χ) = E := by
      have h2 := congrArg (fun s => s.image CPFVtx.root) h
      simp only [cfacet_root] at h2
      calc D.image (Rphi χ) = ((cfacet χ D (1 : W)).image CPFVtx.root).image (Rphi χ) := by rw [cfacet_root]
        _ = ((cfacet χ D (1 : W)).image (Rx χ)).image CPFVtx.root := by rw [Finset.image_image, Finset.image_image]; rfl
        _ = E := h2.symm
    have hED' : ∀ i : DecidableEq (B →₀ ℝ), @Finset.image _ _ i (Rphi χ) D = E := fun i => by rw [← hED]; congr!
    rw [hED' _]
    have hv : ∀ a ∈ D, vtx χ (1 : W) a ∈ verts (cpf cs χ) := fun a ha => face_verts hD1 (Finset.mem_image_of_mem _ ha)
    have hz : ∀ a ∈ D, σ z (lpt χ (Rphi χ a)) = epsC χ a • lpt χ a := by
      intro a ha
      have h3 := (rot_face (cs := cs) (χ := χ) hirr).1 _ (hv a ha)
      have h4 : Rx χ (vtx χ (1 : W) a) ∈ cfacet χ E z := by
        rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
      obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h4
      rw [h3] at hb
      have h5 : b = Rphi χ a := congrArg CPFVtx.root hb
      have h6 : σ z (lpt χ b) = QGFan.eps χ a • σ 1 (lpt χ a) := congrArg CPFVtx.pt hb
      rw [h5, F16.Glue.geometricRepresentation_one_apply, eps_eq hirr (cluster_labels hD ha)] at h6
      exact h6
    refine ⟨hE, z, fun u' => ⟨fun hu => ?_, fun hu => by rw [hu]; exact hz⟩, fun C hC ρ hρ ρ' => ?_⟩
    · refine HXP6JUAux.eq_of_action_on_cluster hirr hE fun b hb => ?_
      rw [← hED] at hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [hu a ha, hz a ha]
    · have h7 : Partner χ E C (z⁻¹ * ρ⁻¹) := by
        have h8 := (partner_iff_joined (χ := χ) (C := C) (D := D) ρ⁻¹ ρ).2 hρ
        rw [inv_mul_cancel, ← joined_iff, ← joined_rx hirr (cfacet_mem_top hC _) hD1, ← h, joined_iff] at h8
        rw [← partner_iff_joined z, mul_inv_cancel_left]
        exact h8
      exact ⟨fun h9 => HXP6JUAux.partner_unique hirr hE hC h9 h7, fun h9 => h9 ▸ h7⟩

theorem cob_ind (t s : Finset (CPFVtx B)) :
    P6THAW.cob (fun r => if r = t then 1 else 0) s = ∑ v ∈ s, if s.erase v = t then F1.sign s v else 0 := by
  unfold P6THAW.cob
  exact Finset.sum_congr rfl fun v _ => by by_cases h : s.erase v = t <;> simp [h]

/-- A chain with pairing zero to every coboundary is a cycle. -/
theorem cyc_of_pair (c : Finset (CPFVtx B) → ℤ)
    (h : ∀ η : Finset (CPFVtx B) → ℤ, ∑ s ∈ top cs χ, c s * P6THAW.cob η s = 0) : IsCyc χ c := by
  unfold IsCyc
  funext t
  have h1 := h (fun r => if r = t.1 then 1 else 0)
  change (F1.bdMatrix _ _ _).mulVec _ t = 0
  rw [← h1, ← Finset.sum_coe_sort]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cob_ind, mul_comm]
  rfl

theorem phiT_ker (hirr : IsIrreducible M) (ψ : Finset (CPFVtx B) → ℤ) {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    PhiT χ o ψ s = ∑ t ∈ top cs χ, om χ o s * om χ o t * jj χ t s * ψ t := by
  unfold PhiT
  rw [form_ker hirr]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single s (fun r _ hr => by rw [if_neg hr]; ring) (fun h => absurd hs h), if_pos rfl]
  ring

theorem jj_rx (hirr : IsIrreducible M) {s t : Finset (CPFVtx B)} (hs : s ∈ top cs χ) (ht : t ∈ top cs χ) :
    jj χ (t.image (Rx χ)) s = jj χ s t := jj_congr (joined_rx hirr hs ht)

theorem phiT_eq (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsTopCycle χ o) (ψ : Finset (CPFVtx B) → ℤ)
    {s : Finset (CPFVtx B)} (hs : s ∈ top cs χ) :
    PhiT χ o ψ s = (-1) ^ Fintype.card B * pull (Rx χ) (P6THAW.Phi χ o ψ) s := by
  have hR := iso_rx (χ := χ) hirr hn ho
  unfold pull
  rw [phiT_ker hirr ψ hs, phi_ker hirr o ψ (hR.map s hs), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [jj_rx hirr ht hs]
  linear_combination (-((-1) ^ Fintype.card B * om χ o t * jj χ t s * ψ t)) * hR.key hs - om χ o s * om χ o t * jj χ t s * ψ t * hR.unit

theorem formRotation (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsOri χ o) : FormRotation χ o := by
  have hR := iso_rx (χ := χ) hirr hn ho.1
  have hA : P6LKGEN.TheoremA χ o := ((P6LKGEN.unitProof_P6LKGEN B W M cs hirr hn χ).2.2.2 o ho.1 ho.2).2.2
  have hJ : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, P6S1.joined χ (s.image (Rx χ)) (t.image (Rx χ)) ↔ P6S1.joined χ s t :=
    fun s hs t ht => joined_rr hirr hn ho.1 hs ht
  have hT : ∀ φ ψ, form χ o ψ φ = ∑ s ∈ top cs χ, φ s * PhiT χ o ψ s := by
    intro φ ψ
    rw [form_ker hirr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [phiT_ker hirr ψ hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hTR := fun ψ (s : Finset (CPFVtx B)) (hs : s ∈ top cs χ) => phiT_eq hirr hn ho.1 ψ hs
  have hz : ∀ ψ, (∀ s ∈ top cs χ, PhiT χ o ψ s = 0) ↔ IsCob χ ψ := by
    intro ψ
    refine Iff.trans ?_ (hA.2.1 ψ)
    constructor
    · intro h s hs
      obtain ⟨t, ht, rfl⟩ := hR.sur s hs
      have h1 := h t ht
      rw [hTR ψ t ht] at h1
      unfold pull at h1
      linear_combination (-1) ^ Fintype.card B * P6THAW.vsign (Rx χ) t * h1
        - P6THAW.vsign (Rx χ) t * P6THAW.vsign (Rx χ) t * P6THAW.Phi χ o ψ (t.image (Rx χ)) * hR.unit
        - P6THAW.Phi χ o ψ (t.image (Rx χ)) * vsq (Rx χ) t
    · intro h s hs
      rw [hTR ψ s hs]
      unfold pull
      rw [h _ (hR.map s hs), mul_zero, mul_zero]
  refine ⟨fun φ ψ => ?_, fun φ ψ => hR.form_inv hirr hJ φ ψ, fun ψ s hs => hR.phi_comm' hirr hJ ψ hs,
    fun c s hs => ⟨hR.pull_push c hs, hR.push_pull c hs⟩, hT, hTR, fun ψ s hs => ?_, fun ψ => ?_, hz, fun c hc => ?_⟩
  · rw [hR.form_left hirr, ← mul_assoc, hR.unit, one_mul, form_ker hirr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    rw [jj_rx hirr ht hs]
    ring
  · obtain ⟨t, ht, rfl⟩ := hR.sur s hs
    rw [hR.push_at _ ht, hTR ψ t ht]
    unfold pull
    linear_combination (-1) ^ Fintype.card B * P6THAW.Phi χ o ψ (t.image (Rx χ)) * vsq (Rx χ) t
  · refine cyc_of_pair _ fun η => ?_
    have h1 := hT (P6THAW.cob η) ψ
    have h2 := (hA.2.1 (P6THAW.cob η)).2 ⟨η, fun _ _ => rfl⟩
    calc _ = ∑ s ∈ top cs χ, P6THAW.cob η s * PhiT χ o ψ s := Finset.sum_congr rfl fun s _ => mul_comm _ _
      _ = form χ o ψ (P6THAW.cob η) := h1.symm
      _ = 0 := Finset.sum_eq_zero fun s hs => by rw [h2 s hs, mul_zero]
  · obtain ⟨ψ, hψ⟩ := hA.2.2.1 c hc
    refine ⟨fun s => (-1) ^ Fintype.card B * push χ (Rx χ) ψ s, fun s hs => ?_⟩
    have h3 : P6THAW.Phi χ o (fun s => (-1) ^ Fintype.card B * push χ (Rx χ) ψ s) (s.image (Rx χ)) =
        (-1) ^ Fintype.card B * P6THAW.Phi χ o (push χ (Rx χ) ψ) (s.image (Rx χ)) := by
      rw [phi_ker hirr o _ (hR.map s hs), phi_ker hirr o _ (hR.map s hs), Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hTR _ s hs]
    unfold pull
    rw [h3, hR.phi_comm hirr hJ ψ hs, hψ s hs]
    linear_combination (-(P6THAW.Phi χ o ψ s)) * vsq (Rx χ) s - P6THAW.Phi χ o ψ s * P6THAW.vsign (Rx χ) s * P6THAW.vsign (Rx χ) s * hR.unit

set_option maxHeartbeats 2000000 in
theorem symmetricForm (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsOri χ o) {T : CPFVtx B → CPFVtx B}
    (hT : Good χ o T) : SymmetricForm χ o T := by
  obtain ⟨d, hd⟩ := hT.iso
  have hA : P6LKGEN.TheoremA χ o := ((P6LKGEN.unitProof_P6LKGEN B W M cs hirr hn χ).2.2.2 o ho.1 ho.2).2.2
  obtain ⟨-, -, -, -, h5, -, -, -, h9, -⟩ := formRotation (χ := χ) hirr hn ho
  have hc : ∀ φ ψ ψ' : Finset (CPFVtx B) → ℤ, (∀ s ∈ top cs χ, ψ s = ψ' s) → form χ o φ ψ = form χ o φ ψ' := by
    intro φ ψ ψ' h
    rw [form_ker hirr, form_ker hirr]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t ht => by rw [h t ht]
  have hpp : ∀ φ ψ, form χ o φ (push χ T (pull T ψ)) = form χ o φ ψ := fun φ ψ => hc _ _ _ fun s hs => hd.push_pull ψ hs
  refine ⟨fun φ ψ => ?_, fun φ => ?_, fun l hl => ?_, fun u φ ψ => ?_⟩
  · rw [hd.form_right hirr, hd.form_right hirr, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_)
    rw [jj_congr (hT.sym t ht s hs)]
    ring
  · rw [← h9 φ]
    constructor
    · intro h s _
      have h1 := h (pull T fun t => if t = s then 1 else 0)
      rw [hpp] at h1
      exact h1
    · intro h ψ
      rw [h5]
      exact Finset.sum_eq_zero fun s hs => by rw [h s hs, mul_zero]
  · let c : Finset (CPFVtx B) → ℤ := fun s => if h : s ∈ top cs χ then l (fun j => if (⟨s, h⟩ : top cs χ) = j then 1 else 0) else 0
    have hlc : ∀ φ : Finset (CPFVtx B) → ℤ, l (fun s => φ s.1) = ∑ s ∈ top cs χ, φ s * c s := by
      intro φ
      rw [LinearMap.pi_apply_eq_sum_univ l]
      refine Eq.trans ?_ (Finset.sum_coe_sort (top cs χ) (fun s => φ s * c s))
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcs : c s.1 = l (fun j => if s = j then 1 else 0) := dif_pos s.2
      rw [hcs, smul_eq_mul]
    obtain ⟨ψ, hψ⟩ := hA.2.2.1 c (cyc_of_pair c fun η => by
      rw [← hl η, hlc]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _)
    refine ⟨pull T ψ, fun φ => ?_⟩
    rw [hpp, hlc]
    exact Finset.sum_congr rfl fun s hs => by rw [hψ s hs]
  · have hu := iso_act (χ := χ) hirr o u
    have hTu : ∀ s ∈ top cs χ, push χ T (push χ (act cs u) ψ) s = push χ (act cs u) (push χ T ψ) s := by
      intro s hs
      obtain ⟨s1, h1, rfl⟩ := hd.sur s hs
      obtain ⟨t, ht, rfl⟩ := hu.sur s1 h1
      have e1 : (t.image (act cs u)).image T = (t.image T).image (act cs u) := by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun v hv => hT.comm u v (face_verts ht hv)
      have e2 : P6THAW.vsign (act cs u) t * P6THAW.vsign T (t.image (act cs u)) = P6THAW.vsign T t * P6THAW.vsign (act cs u) (t.image T) := by
        have a1 := invSign_comp (s := t) (act_vertex_injective u).injOn (hT.inj _ h1)
        have a2 := invSign_comp (s := t) (hT.inj t ht) (act_vertex_injective (cs := cs) u).injOn
        exact a1.symm.trans ((invSign_congr fun v hv => hT.comm u v (face_verts ht hv)).trans a2)
      rw [hd.push_at _ h1, hu.push_at _ ht, e1, hu.push_at _ (hd.map t ht), hd.push_at _ ht]
      linear_combination ψ t * e2
    rw [hc _ _ _ hTu]
    exact hu.form_inv hirr (fun s _ t _ => joined_act u s t) φ _

theorem tau_flip (e : Bool) (a : B →₀ ℝ) : F49.tauC (op χ) e a = F49.tauC χ (!e) a := by
  unfold F49.tauC
  rw [op_prod]
  have : (∃ i, (op χ).colour i ≠ e ∧ a = -simpleRoot i) ↔ (∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i) := by
    refine exists_congr (fun i => and_congr_left (fun _ => ?_))
    rw [op_colour]
    cases e <;> cases χ.colour i <;> simp
  by_cases h : ∃ i, (op χ).colour i ≠ e ∧ a = -simpleRoot i
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

theorem iota_iota (v : CPFVtx B) : iota (iota v) = v := vtx_ext rfl (neg_neg _)

theorem face_iota (s : Finset (CPFVtx B)) : s ∈ cpf cs χ ↔ s.image iota ∈ cpf cs (op χ) := by
  rw [cpf_iff, cpf_iff, gamma_op]
  refine exists_congr fun C => and_congr_right fun _ => exists_congr fun z => ?_
  rw [← iota_cfacet]
  exact (Finset.image_injective iota_inj).eq_iff.symm

theorem vert_iota {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : iota v ∈ verts (cpf cs (op χ)) := by
  obtain ⟨a1, u, a2⟩ := (F44.Vert.mem_verts_cpf cs χ v).mp hv
  have h1 := (F16.CpfApi.mem_cpf_iff cs χ {v}).2
  have hs : ({v} : Finset (CPFVtx B)) ∈ cpf cs χ := (F44.Bridge.singleton_mem_cpf cs χ v).2 ⟨a1, u, a2⟩
  have h2 := (face_iota _).1 hs
  rw [Finset.image_singleton] at h2
  exact F16.cpf_face_subset_verts cs (op χ) _ h2 (Finset.mem_singleton_self _)

theorem iota_S (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    iota (Fx χ Refl.S v) = Fx (op χ) Refl.SR (iota v) := by
  have hv' := vert_iota hv
  have ha := ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1
  obtain ⟨c1, c2⟩ := col_op (χ := χ) hirr ha
  have h1 := (refl_vertex hirr hv).1.1
  have h2 := (refl_vertex hirr hv').2.1
  refine vtx_ext ?_ ?_
  · exact (fx_root Refl.S v ha).trans ((tau_flip false v.root).symm.trans (fx_root Refl.SR (iota v) ha).symm)
  · rw [h2]
    change -(Fx χ Refl.S v).pt = (if col (op χ) v.root = (op χ).order + 1 then (1 : ℝ) else -1) • (-v.pt)
    rw [h1, op_order, c2, smul_neg]
    congr 2
    by_cases h : col χ v.root = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem op_op' (χ : Bicolouring cs) : op (op χ) = χ := op_op

theorem iota_SR (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    iota (Fx χ Refl.SR v) = Fx (op χ) Refl.S (iota v) := by
  have h := iota_S (χ := op χ) hirr (vert_iota hv)
  rw [op_op', iota_iota] at h
  rw [← h, iota_iota]

theorem iota_R (hirr : IsIrreducible M) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    Rx (op χ) (iota (Rx χ v)) = iota v := by
  rw [← rx_split hirr hv, iota_S hirr (fx_verts hirr _ hv), iota_SR hirr hv, r_sr_s hirr (vert_iota hv)]

omit [DecidableEq B] in
theorem otherColouring (hirr : IsIrreducible M) (χ : Bicolouring cs) : OtherColouring χ := by
  have hJ : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, QGFlats.Joined χ s t ↔ QGFlats.Joined (op χ) (t.image iota) (s.image iota) := by
    intro s hs t ht
    rw [← joined_iff, ← joined_iff]
    exact (joined_iota hirr (face_verts hs) (face_verts ht)).symm
  refine ⟨⟨clusters_op hirr, lpt_op⟩, fun a ha => ⟨(col_op hirr ha).1, (col_op hirr ha).2, ?_⟩, iota_iota, face_iota, iota_cfacet,
    fun v hv => ⟨iota_S hirr hv, iota_SR hirr hv, iota_R hirr hv⟩, fun o => ori_op hirr, fun a => ?_, fun a ha b hb => beta_op hirr hb ha,
    hJ, fun C hC D hD ρ => ?_⟩
  · have h := R_op (χ := op χ) ha
    rwa [op_op'] at h
  · rw [← Matrix.det_neg]
    congr 1
    ext i j
    change lpt (op χ) (a j) i = -(lpt χ (a j) i)
    rw [lpt_op]
    rfl
  · rw [← partner_iff_joined (1 : W), hJ _ (cfacet_mem_top hC _) _ (cfacet_mem_top hD _), iota_cfacet, iota_cfacet,
      ← partner_iff_joined (χ := op χ) (1 * ρ), mul_inv_cancel_right]

theorem linkMaps (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (ho : IsOri χ o) (ho' : IsOri (op χ) o') : LinkMaps χ o o' := by
  obtain ⟨e, hi⟩ := iso_iota hirr hn ho ho'
  have hj : ∀ s ∈ top cs χ, ∀ t ∈ top cs χ, jj (op χ) (s.image iota) (t.image iota) = jj χ t s := fun s hs t ht =>
    jj_congr (joined_iota hirr (face_verts ht) (face_verts hs))
  have h2 : ∀ φ, ∀ s ∈ top cs (op χ), P6THAW.Phi (op χ) o' φ s = push χ iota (PhiT χ o (pull iota φ)) s := by
    intro φ s' hs'
    obtain ⟨s, hs, rfl⟩ := hi.sur s' hs'
    rw [hi.push_at _ hs, phi_ker hirr o' φ hs', hi.sum_re, phiT_ker hirr _ hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hj s hs t ht]
    unfold pull
    have k1 := hi.deg s hs
    have k2 := hi.deg t ht
    linear_combination (-(om (op χ) o' (s.image iota) * om (op χ) o' (t.image iota) * jj χ t s * φ (t.image iota))) * hi.unit
      - e * om (op χ) o' (t.image iota) * jj χ t s * φ (t.image iota) * k1
      - P6THAW.vsign iota s * om χ o s * jj χ t s * φ (t.image iota) * k2
  refine ⟨fun φ ψ => ?_, h2, fun φ s' hs' => ?_⟩
  · rw [(formRotation (χ := χ) hirr hn ho).2.2.2.2.1]
    unfold form
    rw [hi.sum_re]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h2 ψ _ (hi.map s hs), hi.push_at _ hs]
    unfold pull
    ring
  · rw [h2 φ s' hs']
    obtain ⟨s, hs, rfl⟩ := hi.sur s' hs'
    rw [hi.push_at _ hs, hi.push_at _ hs, phiT_eq hirr hn ho.1 _ hs]
    ring

end Proofs

theorem unitProof_LINKFORM : UNIT_LINKFORM := by
  intro B W _ _ M _ _ cs hirr hn χ
  obtain ⟨o, h1, h2⟩ := (P6LKGEN.unitProof_P6LKGEN B W M cs hirr hn χ).2.1
  refine ⟨rotationLaw hirr hn h1, otherColouring hirr χ, ⟨o, h1, h2⟩, fun o ho => ⟨formRotation hirr hn ho, fun T hT => ?_, fun o' ho' => linkMaps hirr hn ho ho'⟩⟩
  rcases hT with rfl | ⟨k, rfl⟩
  · exact symmetricForm hirr hn ho (good_sr hirr hn ho.1)
  · exact symmetricForm hirr hn ho (good_rot hirr hn ho.1 k)

end LINKFORM
