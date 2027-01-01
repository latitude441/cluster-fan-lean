/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Fix
public import Library.Base067.SpanLin
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base050.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.Span

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `cos (π / m) ≠ 0` for a natural number `m ≠ 2` (`m = 0`, read as `∞`, gives `π / 0 = 0`, `cos 0 = 1`;
`m = 1` gives `cos π = -1`; `m ≥ 3` gives `0 < π / m < π / 2`). -/
theorem cos_pi_div_ne_zero (m : ℕ) (hm : m ≠ 2) : Real.cos (Real.pi / (m : ℝ)) ≠ 0 := by
  rcases Nat.lt_or_ge m 3 with h | h
  · interval_cases m
    · simp
    · simp
    · exact absurd rfl hm
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm3 : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm0
      linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm3

theorem form_span_span {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    {j j' : Fin pres.r} (hjj : j ≠ j') {x z : B →₀ ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j).B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (hz : z ∈ Submodule.span ℝ (Set.range fun i : (pres.Q j').B =>
      F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j' i)))) :
    F16.CoxeterMatrix.geometricForm M x z = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact F50.SqInherit.form_cross_span cs χ σ pres hP hjj i hz
  | zero => rw [LinearMap.map_zero₂]
  | add x x' _ _ hx hx' => rw [LinearMap.map_add₂, hx, hx', add_zero]
  | smul c x _ hx => rw [LinearMap.map_smul₂, hx, smul_zero]

/-- the library's `l_span` with `hT'm`. -/
theorem l_span' {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (hP' : IsParaPres cs χ σ' pres') (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (Φ : PVtx pres' → PVtx pres) (y : ∀ k, (pres.Q k).G)
    (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
    (hstab : ∀ w : W, w ∈ Set.range (pelt pres') ↔
      ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a)
    (hequiv : ∀ g g', a.image (pact pres g) = a → pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y →
      ∀ v ∈ verts (cpfP pres'), Φ (pact pres' g' v) = pact pres g (Φ v))
    (T' : PVtx pres' → PVtx pres') (hT' : ∀ u ∈ verts (cpfP pres'), Φ (T' u) = T (Φ u))
    (hT'm : Set.MapsTo T' ↑(verts (cpfP pres')) ↑(verts (cpfP pres')))
    (π' : Equiv.Perm (Fin pres'.r)) (hA0' : ∀ x ∈ verts (cpfP pres'), (ofLex (T' x)).1 = π' (ofLex x).1) :
    ∃ ρ : Fin pres'.r → Fin pres.r, (∀ k, π' k = k → π (ρ k) = ρ k) ∧
      ∀ k, π' k = k → ∀ i, F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q (ρ k)).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e (ρ k) i'))) := by

  have hrefl : ∀ (k : Fin pres'.r) (i : (pres'.Q k).B), ∃ g : ∀ j, (pres.Q j).G,
      pelt pres g = (pelt pres y * pres'.y) * cs.simple (pres'.e k i) * (pelt pres y * pres'.y)⁻¹ ∧
        a.image (pact pres g) = a := by
    intro k i
    have hw : pres'.iota k ((pres'.Q k).cs.simple i) ∈ Set.range (pelt pres') :=
      ⟨Pi.mulSingle k ((pres'.Q k).cs.simple i), F50.Common.pelt_mulSingle cs χ σ' pres' hP' k _⟩
    obtain ⟨g, hg, hga⟩ := (hstab _).1 hw
    refine ⟨g, ?_, hga⟩
    rw [hg, hP'.1 k i]
    group

  have hmem : ∀ (k : Fin pres'.r) (i : (pres'.Q k).B), ∃ j : Fin pres.r,
      F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
    intro k i
    obtain ⟨g, hg, -⟩ := hrefl k i
    have hst : (pelt pres y * pres'.y) * cs.simple (pres'.e k i) * (pelt pres y * pres'.y)⁻¹ ∈ stabF cs σ := by
      rw [← hg]
      exact F50.Common.mem_stabF_pelt cs χ σ pres hP g
    obtain ⟨j, hj⟩ := F67.SpanLin.refl_mem cs χ σ pres hP _ _ hst
    refine ⟨j, ?_⟩
    rwa [F16.Glue.geometricRepresentation_mul_apply] at hj

  have hstep : ∀ (k : Fin pres'.r) (j : Fin pres.r) (u v : (pres'.Q k).B),
      (coxeterGraph (pres'.Q k).M).Adj u v →
      F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k u))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) →
      F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k v))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
    intro k j u v huv hu
    obtain ⟨j', hj'⟩ := hmem k v
    by_cases hjj : j' = j
    · rw [← hjj]
      exact hj'
    · exfalso
      have h0 := form_span_span cs χ σ pres hP (Ne.symm hjj) hu hj'
      rw [F16.Glue.geometricForm_geometricRepresentation,
        F50.BetaRefl.form_beta cs χ σ' pres' hP' k u v] at h0
      have hadj : u ≠ v ∧ ((pres'.Q k).M u v ≠ 2 ∨ (pres'.Q k).M v u ≠ 2) := by
        simpa only [F16.coxeterGraph, SimpleGraph.fromRel_adj] using huv
      have hm : (pres'.Q k).M u v ≠ 2 := by
        rcases hadj.2 with h | h
        · exact h
        · rw [(pres'.Q k).M.symmetric u v]
          exact h
      exact cos_pi_div_ne_zero _ hm (neg_eq_zero.1 h0)
  -- along a walk of the (connected) Coxeter graph of `P'_k`
  have hwalk : ∀ (k : Fin pres'.r) (j : Fin pres.r) (u v : (pres'.Q k).B),
      (coxeterGraph (pres'.Q k).M).Walk u v →
      F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k u))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) →
      F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k v))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
    intro k j u v p
    induction p with
    | nil => exact id
    | cons huv p ih => exact fun hu => ih (hstep k j _ _ huv hu)
  -- ONE factor `ρ k` of `P` per factor `k` of `P'`
  have hex : ∀ k : Fin pres'.r, ∃ j : Fin pres.r, ∀ i : (pres'.Q k).B,
      F16.CoxeterSystem.geometricRepresentation cs (pelt pres y)
          (F16.CoxeterSystem.geometricRepresentation cs pres'.y (F16.simpleRoot (pres'.e k i))) ∈
        Submodule.span ℝ (Set.range fun i' : (pres.Q j).B =>
          F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) := by
    intro k
    obtain ⟨i₀⟩ := (pres'.Q k).irr.1
    obtain ⟨j, hj⟩ := hmem k i₀
    refine ⟨j, fun i => ?_⟩
    obtain ⟨p⟩ := (pres'.Q k).irr.2.preconnected i₀ i
    exact hwalk k j i₀ i p hj
  choose ρ hρ using hex

  have hfib : ∀ (k : Fin pres'.r) (v : CPFVtx (pres'.Q k).B),
      (toLex ⟨k, v⟩ : PVtx pres') ∈ verts (cpfP pres') → (ofLex (Φ (toLex ⟨k, v⟩))).1 = ρ k := by
    intro k v hu
    by_contra hne
    have hfix : ∀ i : (pres'.Q k).B, act (pres'.Q k).cs ((pres'.Q k).cs.simple i) v = v := by
      intro i
      obtain ⟨g, hg, hga⟩ := hrefl k i
      have hβ : F16.CoxeterSystem.geometricRepresentation cs (pelt pres y * pres'.y)
          (F16.simpleRoot (pres'.e k i)) ∈
          Submodule.span ℝ (Set.range fun i' : (pres.Q (ρ k)).B =>
            F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e (ρ k) i'))) := by
        rw [F16.Glue.geometricRepresentation_mul_apply]
        exact hρ k i
      have h1 : ∀ m, m ≠ ρ k → g m = 1 :=
        F67.SpanLin.eq_one_of_refl cs χ σ pres hP _ _ (ρ k) hβ g hg
      have h2 : pact pres g (Φ (toLex ⟨k, v⟩)) = Φ (toLex ⟨k, v⟩) :=
        F50.Common.pact_eq_self_of_ne pres g (ρ k) h1 _ hne
      have h3 : pelt pres' (Pi.mulSingle k ((pres'.Q k).cs.simple i)) =
          (pelt pres y)⁻¹ * pelt pres g * pelt pres y := by
        rw [F50.Common.pelt_mulSingle cs χ σ' pres' hP', hP'.1 k i, hg]
        group
      have h4 := hequiv g _ hga h3 _ hu
      rw [h2] at h4
      have h5 : pact pres' (Pi.mulSingle k ((pres'.Q k).cs.simple i)) (toLex ⟨k, v⟩) ∈ verts (cpfP pres') :=
        F50.Common.pact_mem_verts pres' _ _ hu
      have h6 := hbij.injOn h5 hu h4
      rw [F50.Common.pact_mk, Pi.mulSingle_eq_same] at h6
      exact F18.JoinApi.toLex_mk_inj_same.1 h6
    have hv : v ∈ verts (cpf (pres'.Q k).cs (pres'.Q k).chi) := (F50.Common.mem_verts_cpfP pres' k v).1 hu
    obtain ⟨i, hi⟩ := F67.Fix.exists_simple_act_ne (pres'.Q k) v hv
    exact hi (hfix i)
  have hfib' : ∀ x ∈ verts (cpfP pres'), (ofLex (Φ x)).1 = ρ (ofLex x).1 := by
    intro x hx
    exact hfib (ofLex x).1 (ofLex x).2 hx

  refine ⟨ρ, fun k hk => ?_, fun k _ i => hρ k i⟩
  obtain ⟨i₀⟩ := (pres'.Q k).irr.1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : CPFVtx (pres'.Q k).B, v₀ ∈ verts (cpf (pres'.Q k).cs (pres'.Q k).chi) :=
    ⟨_, F50.Common.neg_simple_mem_verts (pres'.Q k).cs (pres'.Q k).chi i₀⟩
  have hu : (toLex ⟨k, v₀⟩ : PVtx pres') ∈ verts (cpfP pres') := (F50.Common.mem_verts_cpfP pres' k v₀).2 hv₀
  have hTu : T' (toLex ⟨k, v₀⟩) ∈ verts (cpfP pres') := hT'm hu
  have hTk : (ofLex (T' (toLex ⟨k, v₀⟩))).1 = k := by
    rw [hA0' _ hu]
    exact hk
  have hΦu : Φ (toLex ⟨k, v₀⟩) ∈ verts (cpfP pres) := F50.Common.verts_link_subset _ _ (hbij.mapsTo hu)
  have hf1 := hfib' _ hTu
  rw [hTk, hT' _ hu, hA0 _ hΦu, hfib' _ hu] at hf1
  exact hf1

end F67.Span
