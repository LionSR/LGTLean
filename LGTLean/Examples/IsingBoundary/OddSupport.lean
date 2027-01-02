/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointEigen
import LGTLean.Examples.IsingBoundary.Ground

/-!
# The support of the odd column and its inverse transform

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue.

The Fourier transform of a real function `f` of the spins is `amplitude f u = ∑_U chi u U * f U`,
for subsets `u` of `V` (functions `V → ZMod 2`), where `chi u U = ∏_{u x = 1} Z_x(U)`. Under it
multiplication by `Z_x Z_y` becomes translation by the pair `pairCharge x y = δ_x + δ_y`, and `X_x`
becomes multiplication by `(−1)^{u x}`. `squareAction L a b` is the transform of `M + C`, where `C`
is the constant `squareOffset L a b = 2L²a + L²b`: `(squareAction h) u = a ∑_{⟨x,y⟩} h (u + δ_x +
δ_y) + b (∑_x (−1)^{u x}) h u`.

Let `J` be a finite set and add to it one auxiliary vertex `∗`. In a finite zero-field ferromagnetic
Ising model that contains `J` and `∗`, let `h(u) = ⟨∏_{x ∈ u} σ_x⟩` and let `g(u)` be the multiple
of `⟨σ_∗ ∏_{x ∈ u} σ_x⟩` with `∑_u g(u) = 1`, for subsets `u` of `J`, written as functions
`J → ZMod 2`. Then `h` vanishes at sets with an odd number of elements and `g` at sets with an even
number; they are called the even and the odd column. `Joint h g` says that `h` and `g` arise in this
way, which requires the unnormalized `g` to be nonzero. `IsJoint h g` says that `(h, g)` is a
pointwise limit of such pairs; here `J` is the set of sites of the square.

Suppose that `h` is positive at all pairs of sites. Then `g` is zero only at sets with an even
number of elements, where the transform of every function that is odd under the flip of all spins
vanishes as well. If in addition `g` is an eigenvector of `squareAction L a b`, then it is the
transform of an odd eigenvector of `M`.

## Main results

* `LGT.Ising.Boundary.IsJoint.odd_support`: transforms of odd functions vanish where `g` does.
* `LGT.Ising.Boundary.IsJoint.odd_inverse`: an odd eigenvector of `M` with transform `g`.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv pairCharge)
open Z2 (flipAll)

variable {L : ℕ} [NeZero L]
  {h g : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {a b t : ℝ}

local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

/-- The functions of a limiting pair have disjoint supports: `h v = 0` if `g v ≠ 0`. -/
theorem IsJoint.disjoint (hj : IsJoint h g) {v : 𝕊} (hv : g v ≠ 0) : h v = 0 := by
  have he := hj.ratios.2 v v
  rw [twice, hj.zero] at he
  have hp := lt_of_le_of_ne (hj.ratios.1 v) hv.symm
  exact (nonpos_of_mul_nonpos_right he hp).antisymm (hj.moment.nonneg _)

/-- Let `h` be positive at all pairs of sites. If `f` is odd under the flip of all spins, then its
transform vanishes at every set at which `g` vanishes. -/
theorem IsJoint.odd_support (hj : IsJoint h g) (hp : ∀ x y, 0 < h (pairCharge x y))
    {f : 𝕌 → ℝ} (hf : ∀ U, f (flipAll U) = -f U)
    (u : 𝕊) (hz : g u = 0) : amplitude f u = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hj.ne.2
  have hs : h (u + v) = 0 := by
    have hc := hj.ratios.2 v (u + v)
    rw [add_left_comm, twice, add_zero, hz] at hc
    have ht := lt_of_le_of_ne (hj.ratios.1 v) hv.symm
    exact (nonpos_of_mul_nonpos_right hc ht).antisymm (hj.moment.nonneg _)
  have he (U : 𝕌) : chi u (signEquiv ∘ flipAll U) = chi u (signEquiv ∘ U) := by
    rw [← cancel_pair u v, chi_add (u + v) v, chi_add (u + v) v,
      odd_if_zero hj.moment hp (u + v) hs, odd_if_zero hj.moment hp v (hj.disjoint hv), neg_mul_neg]
  have hc := sum_flipAll fun U ↦ chi u (signEquiv ∘ U) * f U
  simp only [he, hf, mul_neg, sum_neg_distrib] at hc
  rw [amplitude_apply]
  linarith only [hc]

/-- Let `h` be positive at all pairs of sites and let `squareAction L a b g = t g`. Then `g` is the
transform of a nonzero function `f` that is odd under the flip of all spins and satisfies
`M f = (t − squareOffset L a b) f`. -/
theorem IsJoint.odd_inverse (hj : IsJoint h g) (hp : ∀ x y, 0 < h (pairCharge x y))
    (he : squareAction L a b g = t • g) :
    ∃ f : 𝕌 → ℝ, f ≠ 0 ∧ amplitude f = g ∧ (∀ U, f (flipAll U) = -f U) ∧
      periodicMatrix L a b *ᵥ f = (t - squareOffset L a b) • f := by
  let c := (Fintype.card ((Fin 2 → ZMod L) → ℤˣ) : ℝ)
  let f (U : 𝕌) := ∑ u, chi u (signEquiv ∘ U) * g u / c
  have hf : amplitude f = g := amplitude_inverse g
  refine ⟨f, ?_, hf, ?_, ?_⟩
  · intro hn
    rw [hn, map_zero] at hf
    exact hj.ne.2 hf.symm
  · intro U
    unfold f
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases hz : g u = 0
    · simp [hz]
    rw [odd_if_zero hj.moment hp u (hj.disjoint hz), neg_mul, neg_div]
  apply amplitude_injective
  have hc := amplitude_intertwine a b f
  rw [hf, he] at hc
  rw [map_smul, hf, sub_smul, hc, add_sub_cancel_right]

end LGT.Ising.Boundary
