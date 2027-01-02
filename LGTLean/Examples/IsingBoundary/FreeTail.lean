/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Amplitude
import LGTLean.Examples.IsingBoundary.SlabInfrared

/-!
# Attaching a wave function to the far end of a slab

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`, and
`slabPair L N w τ x y = ⟨σ_x σ_y⟩` is the two-point function. The correlation with the spin at the
origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.

Let `f` be a real function of the spins of one time slice whose Fourier coefficients
`amplitude f u = ∑_U chi u U * f U` in the basis of spin products `chi u` are all nonnegative.
Attach `f` to the slice at time `s` by one more layer of temporal bonds with parameter `w`: this
multiplies the weight of a configuration by `tailWeight w f σ_s = ∑_U ∏_j (1 + w σ_s(j) U(j)) f(U)`.
This factor is a combination of spin products with nonnegative coefficients, so by Griffiths'
inequality it does not decrease correlations. Hence the correlation of two spins on the free face is
at most the same correlation in the presence of `f`.

## Main definitions

* `LGT.Ising.Boundary.terminalKernel`: the weight of the temporal bonds between two configurations.
* `LGT.Ising.Boundary.tailWeight`: the factor due to the attached function.

## Main results

* `LGT.Ising.Boundary.positive_tail`: the factor has nonnegative coefficients in spin products.
* `LGT.Ising.Boundary.tail_monotone`: the comparison of the two correlations.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides signEquiv)

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {w : ℝ}

local notation "𝕁" => J → ZMod 2
local notation "𝕌" => J → Multiplicative (ZMod 2)

/-- The weight `∏_j (1 + w σ_j U_j)` of the temporal bonds between a configuration `σ` with values
`±1` and a configuration `U` with values in `ℤ₂`, the index set of the quantum matrix. -/
def terminalKernel (w : ℝ) (σ : J → ℤˣ) (U : 𝕌) :=
  ∏ j, (1 + w * (((σ j : ℤ) : ℝ) * sgn (U j)))

/-- The factor `∑_U ∏_j (1 + w σ_j U_j) f(U)` by which the function `f`, attached through one layer
of temporal bonds, changes the weight of the configuration `σ` of the last slice. -/
def tailWeight (w : ℝ) (f : 𝕌 → ℝ) (σ : J → ℤˣ) :=
  ∑ U, terminalKernel w σ U * f U

private theorem terminal_expansion (σ : J → ℤˣ) (U : 𝕌) :
    terminalKernel w σ U =
    ∑ u : 𝕁, (∏ j, if u j = 0 then 1 else w) * chi u σ * chi u (signEquiv ∘ U) := by
  let p (j : J) (z : ZMod 2) := (if z = 0 then 1 else w) *
    (if z = 0 then 1 else ((σ j : ℤ) : ℝ)) * (if z = 0 then 1 else sgn (U j))
  have hk (j) : ∑ z, p j z = 1 + w * (((σ j : ℤ) : ℝ) * sgn (U j)) := by
    have hu : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hu, sum_pair zero_ne_one]
    simp [p, mul_assoc]
  refine (sum_prod_eq hk).symm.trans ?_
  exact sum_congr rfl fun u _ ↦ by
    unfold p
    rw [prod_mul_distrib, prod_mul_distrib]
    rfl

omit [DecidableEq V] in
/-- If `w ≥ 0` and `f` has nonnegative Fourier coefficients, then the factor `tailWeight w f` is a
combination of spin products with nonnegative coefficients. -/
theorem positive_tail (hw : 0 ≤ w) {f : 𝕌 → ℝ} (hf : ∀ u, 0 ≤ amplitude f u) (e : J → V) :
    IsPositive (fun σ : V → ℤˣ ↦ tailWeight w f (σ ∘ e)) := by
  classical
  let c (u : 𝕁) := (∏ j, if u j = 0 then 1 else w) * amplitude f u
  have he (σ : V → ℤˣ) :
      tailWeight w f (σ ∘ e) = ∑ u : 𝕁, c u * chi (push univ e u) σ := by
    simp only [tailWeight, terminal_expansion, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    unfold c
    rw [chi_push, amplitude_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [he]
  refine IsPositive.sum _ (f := fun u σ ↦ c u * chi (push univ e u) σ) fun u _ ↦
    (GroupElement.isPositive_chi _).smul (mul_nonneg (prod_nonneg fun j _ ↦ ?_) (hf u))
  split
  exacts [zero_le_one, hw]

variable {L N : ℕ} [NeZero L] [NeZero N] {τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝕌ₗ" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- Let `0 ≤ w, τ < 1` and let `f` have nonnegative Fourier coefficients. The correlation of the
spins at `0` and `p` on the free face, times the partition function with `f` attached at time `s`,
is at most the unnormalized correlation of these spins with `f` attached. -/
theorem tail_monotone (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    {f : 𝕌ₗ → ℝ} (hf : ∀ u, 0 ≤ amplitude f u) (p : 𝕍) (s : ZMod N) :
    faceResponse L N w τ 0 p *
      (∑ σ, tailWeight w f (σ ∘ (fun q ↦ pt L N q s)) *
        weight (bsrc _) (bdst _) (slabCoupling L N w τ) σ) ≤
      ∑ σ, spin {pt L N 0 0} σ * spin {pt L N p 0} σ *
        tailWeight w f (σ ∘ (fun q ↦ pt L N q s)) *
        weight (bsrc _) (bdst _) (slabCoupling L N w τ) σ := by
  have hc := sum_mul_sum_le (src := bsrc (sides L N)) (dst := bdst (sides L N))
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).1)
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).2.le)
    ((isPositive_spin {pt L N 0 0}).mul (isPositive_spin {pt L N p 0}))
    (positive_tail hw hf (fun q ↦ pt L N q s))
  rw [faceResponse, slabPair, mean_eq, div_mul_eq_mul_div,
    div_le_iff₀ (slab_pos hw hw' ht ht')]
  exact hc

end LGT.Ising.Boundary
