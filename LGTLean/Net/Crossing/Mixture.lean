/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BandWeight
import QICLean.Circuit.Core.Channel

/-!
# The weight on a subspace after a circuit with selected outcomes

Let `c` be a circuit from a system `X` to a system `Z`, whose gates may have several outcomes and
may depend on earlier outcomes. A branch `z` is a sequence of outcomes, with Kraus matrix `K_z`.
Selecting a set `S` of branches gives the unnormalized state

    ∑ z ∈ S, K_z ρ K_z*,

whose trace is the probability of `S` when the input is normalized and the gates preserve the
trace. The input `ρ` is a finite mixture of product vectors (`ProductMixture`). Let `W` be a
subspace of the output space and `b ≥ 0`. If every normalized multiple of `K_z` applied to a
product vector, `z ∈ S`, has squared overlap at most `b` with all unit vectors of `W`, then the
selected state `σ` satisfies `Tr (P_W σ) ≤ b Tr σ`. In words: the bound for one branch and a pure
input holds for the conditional state given any set of outcomes.

## Main definitions

* `ManyBody.Crossing.ProductMixture`, `ManyBody.Crossing.selectBranches`.

## Main results

* `ManyBody.Crossing.BandWeightLE.of_branches`: the reduction to one branch and a pure input.
* `ManyBody.Crossing.BandWeightLE.probability`: the bound for a state of trace one.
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

/-- `ρ` is a finite sum of rank-one matrices `|u⟩⟨u|` with `u` a multiple of a product vector. The
coefficients absorb the square roots of the probabilities; no normalization is assumed. -/
def ProductMixture (X : V → Type) (ρ : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → ∀ v, X v → ℂ),
    ρ = ∑ j, let u : Config X → ℂ := c j • fun x ↦ ∏ v, f j v (x v)
             vecMulVec u (star u)

/-- The sum `∑ z ∈ S, K_z ρ K_z*` over a set `S` of branches of the circuit. -/
def selectBranches (ev : Interpretation G) (c : Circuit Γ G X Z) (S : Finset c.Index)
    (ρ : Matrix (Config X) (Config X) ℂ) :=
  ∑ z ∈ S, c.kraus ev z * ρ * (c.kraus ev z)ᴴ

omit [∀ v, DecidableEq (Z v)] in
/-- Selecting all branches gives the completely positive map of the circuit. -/
theorem selectBranches_univ (ev : Interpretation G) (c : Circuit Γ G X Z)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    selectBranches ev c univ ρ = c.map ev ρ := rfl

/-- Let `0 ≤ b` and let `ρ` be a finite mixture of product vectors. Suppose that, for every branch
`z ∈ S`, each unit vector proportional to the image of a product vector under the Kraus matrix of
`z` has squared overlap at most `b` with every unit vector of `W`. Then the state selected by `S`
satisfies `BandWeightLE W b`. -/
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

/-- For a matrix `σ` of trace one, `BandWeightLE W b σ` says `Re Tr (P_W σ) ≤ b`. -/
theorem BandWeightLE.probability {σ : Matrix (Config Z) (Config Z) ℂ}
    (h : BandWeightLE W b σ) (ht : σ.trace = 1) : (W.starProjectionMatrix * σ).trace.re ≤ b := by
  simpa only [BandWeightLE, ht, Complex.one_re, mul_one] using h

end ManyBody.Crossing

end
