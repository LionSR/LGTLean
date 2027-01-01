/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InvariantVacuum

/-!
# Keeping the constant state on links disjoint from the magnetic term

Remove all magnetic terms meeting a set `S` of links. The energy infimum is unchanged
by imposing Gauss' law and requiring that each link of `S` be in the constant state.
Indeed this subspace contains the constant function and is stable under every link
Casimir and under the remaining magnetic term.

This is a variational step towards the screening question in arXiv:1701.06941, §4.2,
lines 1757–1768. It concerns a finite lattice with untruncated links at any coupling.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}

variable (D Λ) in
/-- The subspace constant in every link of `S`. On these links every operator
annihilating the constant function annihilates the state. -/
def constantOnLinks (S : Finset E) : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) where
  carrier := {ψ | ∀ e ∈ S, ∀ K : Module.End ℂ (Space D), K 1 = 0 →
    (system Λ (noMatter V D)).linkEmb e K ψ = 0}
  zero_mem' := fun _ _ _ _ ↦ map_zero _
  add_mem' := fun hx hy e he K hK ↦ by rw [map_add, hx e he K hK, hy e he K hK, add_zero]
  smul_mem' := fun c _ hx e he K hK ↦ by rw [map_smul, hx e he K hK, smul_zero]

variable {S : Finset E} {ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

omit [Fintype V] [Fintype E] in
theorem pureVacuum_mem_constantOnLinks : pureVacuum D V E ∈ constantOnLinks D Λ S := by
  intro e _ K hK
  have h :=
    GaugeSystem.tensor_linkEmb_tprod_of_eq_smul (ML := fun _ ↦ Space D)
      Λ (fun _ ↦ gaugeLink D) (noMatter V D) e K (fun _ ↦ 1) (fun _ ↦ 1)
      (c := 0) (by simpa only [zero_smul] using hK)
  rw [zero_smul] at h
  exact h

omit [Fintype V] [Fintype E] [DecidableEq ι] in
theorem linkEmb_casimir_eq_zero_of_mem_constantOnLinks (T : ι → lieAlgebra D)
    (hψ : ψ ∈ constantOnLinks D Λ S) {e : E} (he : e ∈ S) :
    (system Λ (noMatter V D)).linkEmb e (casimir T) ψ = 0 :=
  hψ e he _ (by simpa using casimir_algebraMap T (1 : ℂ))

omit [Fintype V] [Fintype E] [DecidableEq ι] in
theorem isStable_constantOnLinks (hd : ∀ p, β p ≠ 0 → Disjoint S (plaq p).2.links) :
    IsStable Λ T (noMatter V D) β plaq (constantOnLinks D Λ S) where
  link e φ hφ f hf K hK := by
    by_cases h : f = e
    · subst f
      rw [linkEmb_casimir_eq_zero_of_mem_constantOnLinks T hφ hf, map_zero]
    · rw [← mul_apply_eq_comp, ((system Λ (noMatter V D)).link_commute h K _).eq,
        mul_apply_eq_comp, hφ f hf K hK, map_zero]
  magnetic φ hφ e he K hK := by
    have hc : Commute ((system Λ (noMatter V D)).linkEmb e K)
        (magnetic Λ (noMatter V D) β plaq) := by
      refine Commute.sum_right _ _ _ fun p _ ↦ ?_
      by_cases hp : β p = 0
      · simp [hp]
      have h := Finset.disjoint_left.mp (hd p hp) he
      refine (Commute.smul_right (GaugeSystem.commute_linkEmb_wilsonLoop
        (Λ := Λ) (link := fun _ ↦ gaugeLink D) (matter := noMatter V D) K (plaq p).2 h)
        _).add_right ?_
      exact (GaugeSystem.commute_linkEmb_wilsonLoop (Λ := Λ)
        (link := fun _ ↦ gaugeLink D) (matter := noMatter V D) K (plaq p).2.reverse
        (by rwa [Lattice.Path.links_reverse])).smul_right _
    rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hφ e he K hK, map_zero]

theorem wave_update_of_mem_constantOnLinks (hψ : ψ ∈ constantOnLinks D Λ S)
    {e : E} (he : e ∈ S) (u : E → G) (g : G) :
    wave ψ (Function.update u e g) = wave ψ u := by
  let R : Module.End ℂ (Space D) := (eval g).toLinearMap.smulRight 1
  have hR : (R - 1) 1 = 0 := by simp [R]
  have h := hψ e he _ hR
  rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h
  conv_rhs => rw [← h]
  rw [wave, wave, evalConfig, evalConfig, system, GaugeSystem.tensorFunctional_linkEmb]
  congr 2
  funext f
  by_cases hf : f = e
  · subst f
    ext x
    simp [R]
  · simp [hf]

/-- The wave function depends only on the remaining coordinates. -/
theorem wave_eq_of_mem_constantOnLinks (hψ : ψ ∈ constantOnLinks D Λ S)
    {u v : E → G} (h : ∀ e ∉ S, u e = v e) : wave ψ u = wave ψ v := by
  suffices ∀ s : Finset E, s ⊆ S → ∀ w : E → G, (∀ e ∉ s, w e = v e) →
      wave ψ w = wave ψ v from this S (Finset.Subset.refl S) u h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ w hw
    rw [show w = v from funext fun e ↦ hw e (Finset.notMem_empty _)]
  | @insert e s _ ih =>
    intro hs w hw
    rw [← wave_update_of_mem_constantOnLinks hψ (hs (Finset.mem_insert_self e s)) w (v e)]
    refine ih (Finset.Subset.trans (Finset.subset_insert _ _) hs) _ fun f hf ↦ ?_
    by_cases hfe : f = e
    · simp [hfe]
    · rw [Function.update_of_ne hfe, hw f (by simp [hf, hfe])]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- A lower bound tested just on the gauge-invariant states that are constant
on the free links bounds the unrestricted energy infimum from below. -/
theorem le_leastEnergy_of_constantOnLinks (hT : IsColourBasis T) (ha : ∀ e, 0 < a e)
    (hd : ∀ p, β p ≠ 0 → Disjoint S (plaq p).2.links) {r : ℝ}
    (hr : ∀ φ ∈ (system Λ (noMatter V D)).physical, φ ∈ constantOnLinks D Λ S → φ ≠ 0 →
      r * (latticeInner (noMatterBasis V) μ φ φ).re ≤
        (latticeInner (noMatterBasis V) μ φ
          (couplingHamiltonian Λ (noMatter V D) T a β plaq φ)).re) :
    r ≤ leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) := by
  let L := (system Λ (noMatter V D)).physical ⊓ constantOnLinks D Λ S
  have hv : pureVacuum D V E ∈ L := ⟨pureVacuum_mem_physical Λ, pureVacuum_mem_constantOnLinks⟩
  have h := isStable_physical (Λ := Λ) (noMatter V D) β plaq hT
  have h' := isStable_constantOnLinks (D := D) (T := T) hd
  have hst : IsStable Λ T (noMatter V D) β plaq L :=
    ⟨fun e φ hφ ↦ ⟨h.link e φ hφ.1, h'.link e φ hφ.2⟩,
      fun φ hφ ↦ ⟨h.magnetic φ hφ.1, h'.magnetic φ hφ.2⟩⟩
  rw [← minMaxValue_zero_eq_leastEnergy_of_pureVacuum_mem μ hD hU hT ha β plaq hst hv]
  refine le_csInf (rayleighBounds_nonempty _ _ hD hU _ (Submodule.span_singleton_le_iff_mem
    _ _ |>.mpr hv) (finrank_span_singleton pureVacuum_ne_zero)) ?_
  rintro t ⟨W, hW, hk, ht⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨φ, hφ⟩, hne⟩ := exists_ne (0 : W)
  have hn : φ ≠ 0 := fun h ↦ hne (Subtype.ext h)
  exact le_of_mul_le_mul_right ((hr φ (hW hφ).1 (hW hφ).2 hn).trans (ht φ hφ))
    (re_latticeInner_self_pos μ hD hU _ hn)

end LGT.YangMills
