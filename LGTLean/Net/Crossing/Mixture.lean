/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BandWeight
import QICLean.Circuit.Core.Channel

/-!
# Postselected band weight for mixtures

An estimate proved on normalized branches for pure product inputs
applies unchanged to any finite incoherent mixture and any subset of
the classical outcomes. The trace of the selected output is its total
success weight.

This belongs with the finite-dimensional subspace tools in QICLean.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

open QuantumCircuit

variable {V : Type} [Fintype V] [DecidableEq V] {D S : Finset V} {X Y Z : V → Type}
  {Γ : QuantumCircuit.Geometry V} {G : Finset V → (V → Type) → (V → Type) → Type 1} [GateFamily G]
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  {b : ℝ} {ρ : Matrix (Config X) (Config X) ℂ}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config Z))}

/-- A finite mixture of pure product inputs. The product factors need
not be normalized. The complex coefficients absorb the square roots
of the probabilities. -/
def ProductMixture (X : V → Type) (ρ : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → ∀ v, X v → ℂ),
    ρ = ∑ j, let u : Config X → ℂ := c j • fun x ↦ ∏ v, f j v (x v)
             vecMulVec u (star u)

/-- The operation restricted to an arbitrary set of outcomes. -/
def selectBranches (ev : Interpretation G) (c : Circuit Γ G X Z) (S : Finset c.Index)
    (ρ : Matrix (Config X) (Config X) ℂ) :=
  ∑ z ∈ S, c.kraus ev z * ρ * (c.kraus ev z)ᴴ

omit [∀ v, DecidableEq (Z v)] in
theorem selectBranches_univ (ev : Interpretation G) (c : Circuit Γ G X Z)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    selectBranches ev c univ ρ = c.map ev ρ := rfl

/-- It suffices to consider pure inputs and a single outcome at a time. -/
theorem BandWeightLE.of_branches (hb : 0 ≤ b) (ev : Interpretation G) (c : Circuit Γ G X Z)
    (S : Finset c.Index) (hρ : ProductMixture X ρ)
    (h : ∀ z ∈ S, ∀ (α : ℂ) (f : ∀ i, X i → ℂ) (u : EuclideanSpace ℂ (Config Z)),
      u.ofLp = α • (c.kraus ev z *ᵥ fun x ↦ ∏ i, f i (x i)) → ‖u‖ = 1 →
      ∀ v ∈ W, ‖v‖ = 1 → ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ b) :
    BandWeightLE W b (selectBranches ev c S ρ) := by
  obtain ⟨m, a, f, rfl⟩ := hρ
  refine BandWeightLE.sum fun z hz ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine BandWeightLE.sum fun j _ ↦ ?_
  apply BandWeightLE.branch hb
  intro w hw
  refine h z hz (w * a j) (f j) _ ?_ hw
  change w • (c.kraus ev z *ᵥ (a j • _)) = _
  rw [mulVec_smul, smul_smul]

theorem BandWeightLE.probability {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : BandWeightLE W b σ) (ht : σ.trace = 1) : (W.starProjectionMatrix * σ).trace.re ≤ b := by
  simpa only [BandWeightLE, ht, Complex.one_re, mul_one] using h

end ManyBody.Crossing

end
