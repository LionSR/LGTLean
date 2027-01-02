/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FluxTail
import LGTLean.Net.WindowTail

/-!
# Electric cutoff on a spectral subspace of the Yang–Mills Hamiltonian

The cutoff on every link approximates every superposition of eigenvectors in a
fixed energy interval. There is a factor for the number of links, independent
of the dimension of the spectral subspace. The energy origin is the infimum
on the full space, also when the subspace imposes a Gauss law.

The Hamiltonian is that of arXiv:1503.02312v2, `eq:KS_Ham` (line 699).
For the question of the original energy window in the circle case, see
Liang and Qian, arXiv:2611.14188v3, `sections/tail.tex`, lines 47–63.
Here the group and the normalization are those of `exists_basis_hasTailEnergy`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct Topology InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} (hU : ∀ g, D g ∈ unitaryGroup n ℂ) [DecidableEq ι]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {a : E → ℝ} (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

variable {C a₀ w : ℝ} (hT : IsColourBasis T) (hC0 : 0 < C)
  (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (ha₀ : 0 < a₀) (ha : ∀ e, a₀ ≤ a e)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup)
  (hw : ∀ e, ∑ p with e ∈ (plaq p).2.links, 2 * ‖β p‖ * Fintype.card n ≤ w)

variable {matter β plaq}
  {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  (hL : IsStable Λ T matter β plaq L)

local notation "𝓗" => couplingHamiltonian Λ matter T a β plaq

local notation "E₀" => leastEnergy bM μ 𝓗

include hU hT hC0 hC ha₀ ha hplaq hw hL

/-- **Simultaneous electric cutoff on the entire energy window.** The state may be
any vector in the closed span of the eigenvectors with energy in `[E₀,E₀+B]`.
Every factor is strictly less than one for a positive link cost. -/
theorem infDist_cutoffStates_sq_le_of_mem_energySpan {B : ℝ} (hB : 0 ≤ B)
    {Ψ : StateSpace bM μ hD L} (hΨ : Ψ ∈ (energySpan
      (closedOperator bM μ hD _ (hL.hamiltonian a)) (Set.Icc E₀ (E₀ + B))).topologicalClosure)
    {m : ℕ} (N : ℕ) (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < linkCost (a₀ * C) w B j) :
    Metric.infDist Ψ (toStateSpace bM μ hD L '' {x : L | x.val ∈
        cutoffStates E MM (casimirCutoff T (C * N ^ 2))}) ^ 2 ≤
      Fintype.card E *
        ((∏ j ∈ Finset.Ico m (N + 1),
          w / Real.sqrt ((linkCost (a₀ * C) w B j) ^ 2 + w ^ 2)) * ‖Ψ‖) ^ 2 := by
  classical
  obtain ⟨κ, b, ev, hb, hev, -, -, h⟩ :=
    exists_basis_hasTailEnergy bM μ (hD := hD) hU matter β plaq hT hC0 hC ha₀ ha hplaq hw
  obtain ⟨W, hW, hgr⟩ := exists_unitary_coefficients bM μ (hD := hD) hU hT
    (fun e ↦ ha₀.trans_le (ha e)) hb hL
  let A := (operatorOn (M := L) (toL2Closure (productBasis bM fun _ : E ↦ b) L)
    ((𝓗).restrict (hL.hamiltonian a))).closure
  obtain ⟨Φ, rfl⟩ := W.surjective Ψ
  have hΦ : Φ ∈ (energySpan A (Set.Icc E₀ (E₀ + B))).topologicalClosure := by
    rw [← W.symm_apply_apply Φ]
    refine mem_closure_energySpan_of_intertwines
      W.symm.toContinuousLinearEquiv.toContinuousLinearMap ?_ hΨ
    intro x y hxy
    exact (hgr (W.symm x) (W.symm y)).1 (by simpa only [W.apply_symm_apply])
  have hcost : ∀ j : ℕ, E₀ + (a₀ * C * j ^ 2 - 2 * w) - (E₀ + B) =
      linkCost (a₀ * C) w B j := fun j ↦ by rw [linkCost]; ring
  have h1 := HasTailEnergy.norm_sub_starProjection_forall_sq_le_of_mem_energySpan
    h hB (m := m) N (fun j hj ↦ sub_pos.1 ((hcost j).symm ▸ hm j hj)) hΦ
  simp only [hcost] at h1
  rw [cutoffStates_eq_height bM hC0 hev, W.norm_map]
  exact (pow_le_pow_left₀ Metric.infDist_nonneg (infDist_le_norm_sub_starProjection
    (cutoffEnd_height_mem bM hC0 hev hL N) W hW Φ) 2).trans h1

end LGT.YangMills
