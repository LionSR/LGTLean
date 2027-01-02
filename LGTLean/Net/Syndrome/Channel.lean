/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Concentration
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# Violated checks in the output of a shallow protocol

Let `V` be a finite set of sites, and let `X v` be the finite set of basis labels at `v`; the
Hilbert space has the basis `Config X = ∏ v, X v`. Let `P q` be finitely many commuting orthogonal
projections on it (`Checks P`) and `H = count P = ∑ q, (1 - P q)`.

The state is the output `Φ ρ` of a nonadaptive protocol of depth at most `d` (`IsProtocol Γ d Φ`:
a circuit of trace preserving local maps on the cells of the geometry `Γ`, in which no gate
depends on an earlier outcome), applied to a normalized mixture `ρ` of product states
(`ProductMixture B ρ`). The proposition `Achieves Γ X Y F d` says that some such protocol, with
some finite input alphabets, has an output of weight at least `F` in the subspace `Y`.

Let `D j`, `j ∈ J`, be pairwise disjoint sets of checks. Suppose that for every `T ⊆ J` the
largest weight that can be reached in depth `d` in the subspace where all checks in
`⋃_{j ∈ T} D j` are satisfied is at most `a ^ |T|`. Then every output state has mean energy
`Re tr (H Φ(ρ)) ≥ (1 - a) |J|`, and `z ^ k * Re tr (P_{H ≤ k} Φ(ρ)) ≤ ((1 - z) a + z) ^ |J|` for
`0 ≤ z ≤ 1`.

This is `ManyBody.Syndrome.Checks.concentration` for the state `Φ ρ`. The bounds on reachable
weights are a hypothesis here.

## Main results

* `ManyBody.Syndrome.positive`: a protocol maps a mixture of product states to a positive
  semidefinite matrix.
* `ManyBody.Syndrome.Checks.channel`: the lower bound on the mean and the bound on the lower tail.
-/

open Finset Matrix QuantumCircuit ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

open LGT Visibility.Dilation
open scoped ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {B X : V → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
  {ρ : Matrix (Config B) (Config B) ℂ} {d : ℕ}

omit [∀ i, DecidableEq (X i)] in
/-- The output of a protocol on a finite mixture of pure product states is positive semidefinite. -/
theorem positive (h : IsProtocol Γ d Φ) (hp : ProductMixture B ρ) :
    (Φ ρ).PosSemidef := by
  obtain ⟨c, _, _, rfl, _⟩ := h
  have hr : ρ.PosSemidef := by
    obtain ⟨n, a, f, rfl⟩ := hp
    exact posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self_star _
  rw [← selectBranches_univ, selectBranches]
  exact posSemidef_sum _ fun _ _ ↦ hr.mul_mul_conjTranspose_same _

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {P : ι → Module.End ℂ (EuclideanSpace ℂ (Config X))} {D : J → Finset ι} {a : ℝ}

/-- Let `H = ∑ q, (1 - P q)` for commuting orthogonal projections `P q`, and let the sets of
checks `D j`, `j ∈ J`, be pairwise disjoint. Suppose that for every `T ⊆ J` no protocol of depth
at most `d` on a normalized mixture of product states reaches a weight above `a ^ |T|` in the
subspace where all checks in `⋃_{j ∈ T} D j` hold. Then in the output `Φ ρ` of any such protocol
the mean of `H` is at least `(1 - a) |J|`, and the probability of `H ≤ k` multiplied by `z ^ k` is
at most `((1 - z) a + z) ^ |J|`, for all `k` and all `0 ≤ z ≤ 1`. -/
theorem Checks.channel [∀ i, Nonempty (B i)] (h : Checks P)
    {H : Module.End ℂ (EuclideanSpace ℂ (Config X))} (he : H = count P)
    (hΦ : IsProtocol Γ d Φ) (hp : ProductMixture B ρ) (ht : ρ.trace = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hc : ∀ (T : Finset J) (F : ℝ), Achieves Γ X (clean P (T.biUnion D)) F d →
      F ≤ a ^ T.card) :
    (1 - a) * Fintype.card J ≤ (toEuclideanLin.symm H * Φ ρ).trace.re ∧
      ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      z ^ k * ((spectralSubspace H (Set.Iic (k : ℝ))).starProjectionMatrix * Φ ρ).trace.re ≤
        ((1 - z) * a + z) ^ Fintype.card J :=
  h.concentration he (positive hΦ hp) ((trace_protocol hΦ ρ).trans ht) hd
    fun T ↦ hc T _ (.protocol hΦ hp ht le_rfl)

end ManyBody.Syndrome

end
