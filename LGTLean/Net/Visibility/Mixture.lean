/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Basis
import LGTLean.Net.Crossing.Mixture

/-!
# Separable mixtures obey the same depth bounds

The input factors and individual summands need no normalization.
Charge a pure input by its trace and sum over the mixture.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow
open QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {Γ : QuantumCircuit.Geometry V} {B : ℝ}
  {ρ : Matrix (Config X) (Config X) ℂ}
  {Y : Submodule ℂ (EuclideanSpace ℂ (Config X))}

omit [∀ v, DecidableEq (X v)] in
theorem overlap (hv : v ∈ W) (hn : ‖v‖ = 1) (w : ℋ) :
    ‖⟪w, v⟫_ℂ‖ ^ 2 ≤ ‖W.starProjection w‖ ^ 2 := by
  have he := W.starProjection_inner_eq_zero w v hv
  rw [inner_sub_left, sub_eq_zero] at he
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [hn, mul_one] using (norm_inner_le_norm (𝕜 := ℂ) (W.starProjection w) v)) _

/-- A bound on normalized outputs for pure product inputs bounds
the mixture and every target subspace of the band. -/
theorem mixture (hY : Y ≤ W) (c : UnitaryCircuit Γ X) (hρ : ProductMixture X ρ)
    (hB : 0 ≤ B)
    (h : ∀ (p : ∀ i, X i → ℂ) (α : ℂ) (u : ℋ),
      u.ofLp = α • (c.op *ᵥ productVector p) → ‖u‖ = 1 → ‖W.starProjection u‖ ^ 2 ≤ B) :
    BandWeightLE Y B (c.op * ρ * c.opᴴ) := by
  obtain ⟨n, a, f, rfl⟩ := hρ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine BandWeightLE.sum fun j _ ↦ ?_
  apply BandWeightLE.branch hB
  intro z hz v hv hn
  refine (overlap (hY hv) hn _).trans (h (f j) (z * a j) _ ?_ hz)
  change z • (c.op *ᵥ (a j • productVector (f j))) = _
  rw [mulVec_smul, smul_smul]

theorem output_trace (c : UnitaryCircuit Γ X) (hρ : ρ.trace = 1) :
    (c.op * ρ * c.opᴴ).trace = 1 := by
  rw [trace_mul_cycle, c.conjTranspose_op_mul_op, Matrix.one_mul, hρ]

end ManyBody.Visibility

end
