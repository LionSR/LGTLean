/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.EffectiveCost
import LGTLean.Models.YangMills.ExteriorFlux.WeightedSpectrum
import LGTLean.Models.YangMills.StaticSpectrum

/-!
# Magnetic lower bounds from transport of the central charge

At strong coupling, every physical magnetic energy above the vacuum pays for
a forest carrying its central flux. Each edge is charged the cheaper of
the unsplit and fully split exterior costs after the dressing deduction.
The forest can be chosen inside the support of a physical electric state.
The weights may vary from link to link.

We use the conjugated basis convention of arXiv:1409.3085v2, lines 356–362.
Thus the divergence of the flux is the negative of the matter charge.
-/

open Matrix ManyBody MeasureTheory Finset LGT.CompactGroup
open scoped TensorProduct

noncomputable section

namespace LGT.RepFunctions

open YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} {w : E → ℝ} {r : ℝ}

section Transport

variable {ι : Type*} {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}

/-- The bound charges every excited representation. An excited neutral
representation costs at least the adjoint Casimir and can pay the deduction. -/
theorem IsFluxMinimum.effectiveFluxCost_le (h : IsFluxMinimum C q A) (hN : 2 ≤ N)
    {u : ℝ} (hu : 0 ≤ u) (hr : r ≤ u * fundamentalCasimir (Fin N)) (J : ι) :
    effectiveFluxCost u r (q J) ≤ u * C J - if C J ≠ 0 then r else 0 := by
  by_cases hz : q J = 0
  · rw [hz, effectiveFluxCost_zero]
    by_cases hj : C J = 0
    · simp [hj]
    rw [ite_eq_left hj]
    have hsep := h.separation J (by rw [hz]; exact mt h.zero_iff.mpr hj)
    have hs : exteriorSeparation N 0 = N := by simp [exteriorSeparation, hN]
    rw [hz, fluxCost_zero, zero_add, ZMod.val_zero, hs] at hsep
    have hcf : fundamentalCasimir (Fin N) ≤ N := by
      rw [fundamentalCasimir, Fintype.card_fin, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (N : ℝ)]
    exact sub_nonneg.mpr (hr.trans (mul_le_mul_of_nonneg_left (hcf.trans hsep) hu))
  have hj := ((fluxCost_pos hz).trans_le (h.le J)).ne'
  refine (RepFunctions.effectiveFluxCost_le u r (q J)).trans ?_
  rw [ite_eq_right hz, ite_eq_left hj]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (h.le J) hu) le_rfl

variable [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}

/-- Cycle elimination with the concave envelope as primary objective and
the bare Casimir as a strictly concave tie-breaker. -/
theorem IsFluxMinimum.exists_effective_forest (h : IsFluxMinimum C q A) (hN : 2 ≤ N)
    (hw : ∀ e, 0 < w e) (hr : ∀ e, r ≤ w e * fundamentalCasimir (Fin N)) (J : E → ι) :
    ∃ l : E → ZMod N, Λ.divergence l = Λ.divergence (fun e ↦ q (J e)) ∧
      (∀ e, C (J e) = 0 → l e = 0) ∧
      (Λ.sublattice (univ.filter fun e ↦ l e ≠ 0) id).IsForest ∧
      (∑ e, effectiveFluxCost (w e) r (l e)) ≤
        ∑ e, w e * C (J e) - r * (univ.filter fun e ↦ C (J e) ≠ 0).card := by
  obtain ⟨l, hd, hz, hF, hl⟩ := Lattice.exists_subforest_of_concave (Λ := Λ) (a := 1)
    (b := fun e y ↦ effectiveFluxCost (w e) r y) (c := fun e y ↦ w e * fluxCost y)
    (δ := fun e ↦ w e * ((N : ℝ) + 1) / (2 * N))
    (fun e _ ↦ effectiveFluxCost_concavity (hw e).le (hr e)) (fluxCost_concavity w)
    (fun e ↦ by have := hw e; positivity) (fun e ↦ q (J e))
  refine ⟨l, hd, fun e he ↦ hz e (by rw [h.zero_iff.mp he, h.right_inv 0]), hF, hl.trans ?_⟩
  have hsum := sum_le_sum (s := univ) fun e _ ↦
    h.effectiveFluxCost_le hN (hw e).le (hr e) (J e)
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ r] at hsum
  exact hsum

omit [DecidableEq V] in
theorem sum_effectiveFluxCost_path (w : E → ℝ) (r : ℝ) (a : ZMod N) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (∑ e, effectiveFluxCost (w e) r (p.flow e • a)) =
      ∑ e ∈ p.links, effectiveFluxCost (w e) r a := by
  rw [← sum_subset (subset_univ p.links) (f := fun e ↦ effectiveFluxCost (w e) r (p.flow e • a))
    (fun e _ h ↦ by simp [p.flow_eq_zero_of_notMem_links h, effectiveFluxCost_zero])]
  refine sum_congr rfl fun e he ↦ ?_
  rcases p.flow_eq_one_or_neg_one hp e he with h | h <;> simp [h, effectiveFluxCost_neg]

end Transport

variable [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type}
  {matter : ∀ v, Matter (specialUnitaryHom (Fin N)) (Module.End ℂ (MM v))}
  {z : specialUnitaryGroup (Fin N) ℂ} {Q : V → ZMod N}

local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "D₀" => specialUnitaryHom (Fin N)
local notation "R₀" => dualFamily G₀

/-- Joint *physical* link energies lift to representation labels of
prescribed divergence. No minimization or magnetic hypothesis is needed. -/
theorem exists_labels_of_mem_physicalLinkEnergies
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (hT : IsColourBasis T) (hz : D₀ z = rootN N • 1)
    (hQ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m =
      (fluxPhase (-Q v) : ℂ) • m)
    {ξ : E → ℝ} (hξ : ξ ∈ physicalLinkEnergies Λ matter T) :
    ∃ (ι : Type) (C : ι → ℝ) (q : ι → ZMod N) (A : ZMod N → ι) (J : E → ι),
      IsFluxMinimum C q A ∧ Λ.divergence (fun e ↦ q (J e)) = Q ∧ C ∘ J = ξ := by
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hb := isIrrepBasis_repBasis μ continuous_specialUnitaryHom R₀
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R₀ hT
  obtain ⟨q, A, ha, hq⟩ := exists_flux_minimum hz hb hT hC
  obtain ⟨ψ, hψ, p, hp, he⟩ :=
    exists_repr_of_mem_physicalLinkEnergies bM (ev := fun i ↦ C i.1) hC hξ
  have hd := divergence_irrep_of_physical (ρ := fun v _ ↦ -Q v) (bM := bM) hb
    (mem_center_of_eq_rootN hz) hq (fun v i ↦ hQ v (bM v i)) hψ (m := p.1) (j := p.2) hp
  simp only [neg_neg] at hd
  exact ⟨_, C, q, A, fun e ↦ (p.2 e).1, ha, hd, he⟩

variable [MeasurableSpace G₀] [BorelSpace G₀] {μ : Measure G₀}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [∀ v, Fintype (κM v)]
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {Δ v : ℝ} {k d : ℕ} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}

/-- **Forest bound for arbitrary static charges in the magnetic theory.**
The reference energy is the pure vacuum for the very same magnetic couplings.
A single forest witnesses the bound, independently of the size of the graph. -/
theorem exists_forest_le_minMaxValue (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hz : D₀ z = rootN N • 1)
    (hQ : ∀ u (m : MM u), ((matter u).charge z : Module.End ℂ (MM u)) m =
      (fluxPhase (-Q u) : ℂ) • m)
    (hs : IsStrongCoupling Λ N w plaq β (fundamentalCasimir (Fin N)) Δ v k d)
    {m : ℕ} (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T w β plaq)
      (system Λ matter).physical m).Nonempty) :
    ∃ l : E → ZMod N, Λ.divergence l = Q ∧
      (Λ.sublattice (univ.filter fun e ↦ l e ≠ 0) id).IsForest ∧
      (∑ e, effectiveFluxCost (w e) (dressingError v k d) (l e)) ≤
        minMaxValue bM μ (couplingHamiltonian Λ matter T w β plaq) (system Λ matter).physical m -
          vacuumEnergy Λ T μ w plaq β := by
  letI : Fact (1 < N) := ⟨hN⟩
  have hc := hasLinkGap_specialUnitary hT
  obtain ⟨ξ, hξ, hh⟩ := exists_physicalLinkEnergies_minMaxValue continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hc (by simpa only [Fintype.card_fin] using hs) hne
  obtain ⟨_, C, q, A, J, ha, hd, rfl⟩ :=
    exists_labels_of_mem_physicalLinkEnergies bM hT hz hQ hξ
  have hr : dressingError v k d ≤ Δ := sub_nonneg.mp hs.linkGap_nonneg
  obtain ⟨l, hl, _, hf, hle⟩ := ha.exists_effective_forest (Λ := Λ) hN
    (hs.link_pos hc.pos) (fun e ↦ hr.trans (hs.le_link e)) J
  refine ⟨l, hl.trans hd, hf, hle.trans ?_⟩
  simp only [Function.comp_apply] at hh
  linarith only [(abs_le.mp hh).1]

end LGT.RepFunctions
