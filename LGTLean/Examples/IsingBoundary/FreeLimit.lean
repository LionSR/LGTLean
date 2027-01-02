/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreePower
import LGTLean.Examples.IsingBoundary.Ground

/-!
# Free face correlations in the limit of continuous imaginary time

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
becomes multiplication by `(−1)^{u x}`. `boundaryAmplitude f u = amplitude f u / amplitude f 0` is
the transform normalized to `1` at the empty set. If `f` is a ground state this is the correlation
of the spins in `u` at a free end of the imaginary-time evolution, with `f` at the other end.

The slab is the classical Ising model on `(ℤ/L)² × {0, …, N−1}`, periodic in space and free at the
two ends of the time direction, with bond parameter `τ` on spatial bonds and `w` on temporal bonds
(`slabCoupling L N w τ`). `pt L N p s` is the vertex at position `p` and time `s`. The correlation
with the spin at the origin of the free face is `faceResponse L N w τ s p = ⟨σ_{(0,0)} σ_{(p,s)}⟩`.
With the time step `1/(m+1)` the parameters are `w = exp (−2b/(m+1))` (`stepTime b m`) and
`τ = tanh (a/(m+1))`.

For `a, b > 0` and a ground state `v`, the correlation of the spins at `0` and `p` on the free face
of a slab of temporal length `T` is, in the limit `m → ∞`, at most `boundaryAmplitude v {0, p}`.
Hence a lower bound on free face correlations for infinitely many `m` gives a lower bound on the
ground state amplitude. The ground state is attached to the far end of the slab; since it is an
eigenvector of the limiting evolution `e^{T M}`, the length `T` is arbitrary and no limit `T → ∞` is
needed.

## Main results

* `LGT.Ising.Boundary.free_end_eventually_lt`: the comparison in the limit.
* `LGT.Ising.Boundary.exp_action`: the exponential of a matrix on its eigenvectors.
-/

open Matrix Finset Filter
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

/-- For a real symmetric matrix `A`, `e^{t A}` acts on each vector of the eigenbasis of `A`, with
eigenvalue `E`, by multiplication by `e^{t E}`. -/
theorem exp_action {Y : Type*} [Fintype Y] [DecidableEq Y]
    {A : Matrix Y Y ℝ} (h : A.IsHermitian) (t : ℝ) (i : Y) :
    NormedSpace.exp (t • A) *ᵥ h.eigenfunction i =
      Real.exp (t * h.eigenvalues i) • h.eigenfunction i := by
  funext x
  simp only [mulVec, dotProduct, h.exp_smul_apply, sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  have he (j) : (∑ y, Real.exp (t * h.eigenvalues j) *
      (h.eigenfunction j x * h.eigenfunction j y) * h.eigenfunction i y) =
      Real.exp (t * h.eigenvalues j) * h.eigenfunction j x * if j = i then 1 else 0 := by
    rw [← h.sum_eigenfunction_mul j i, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp [he]

variable {L : ℕ} [NeZero L] {a b : ℝ}
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕁" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem transfer_limit (T : ℕ) {i : 𝕌} {r : ℝ}
    (z : 𝕁) :
    let f := r • (𝕄).eigenfunction i
    Tendsto (fun m ↦ amplitude (stepMatrix L a b m ^ (T * (m + 1)) *ᵥ f) z) atTop
      (𝓝 (Real.exp ((T : ℝ) * (𝕄).eigenvalues i) * amplitude f z)) := by
  intro f
  have hc : Continuous (fun X : Matrix (𝕌) (𝕌) ℝ ↦ amplitude (X *ᵥ f) z) := by
    simp only [amplitude_apply, mulVec, dotProduct]
    fun_prop
  have hl := ((tendsto_stepMatrix (l := L) a b).pow T)
  rw [exp_pow] at hl
  have he : NormedSpace.exp ((T : ℝ) • periodicMatrix L a b) *ᵥ f =
      Real.exp ((T : ℝ) * (𝕄).eigenvalues i) • f := by
    unfold f
    rw [Matrix.mulVec_smul, exp_action (𝕄), smul_comm]
  have hu := (hc.tendsto _).comp hl
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul] at hu
  exact hu.congr fun m ↦ by simp only [Function.comp_apply, ← pow_mul, Nat.mul_comm (m + 1) T]

/-- Let `a, b > 0`, let `v` be a ground state, and let `boundaryAmplitude v {0, p} < c`. Then, for
every integer `T ≥ 1` and all sufficiently large `m`, the correlation of the spins at `0` and `p` on
the free face of the slab with `T (m+1)` slices and time step `1/(m+1)` is less than `c`. -/
theorem free_end_eventually_lt (ha : 0 < a) (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (T : ℕ) [NeZero T] (p : 𝕍) {c : ℝ}
    (h : boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 p) < c) :
    ∀ᶠ m : ℕ in atTop, faceResponse L (T * (m + 1)) (stepTime b m)
      (Real.tanh (a / (m + 1))) 0 p < c := by
  let r := (amplitude ((𝕄).eigenfunction i) 0)⁻¹
  let f := r • (𝕄).eigenfunction i
  have hf : amplitude f = boundaryAmplitude ((𝕄).eigenfunction i) := by
    unfold f
    rw [map_smul]
    exact funext fun _ ↦ (div_eq_inv_mul _ _).symm
  have hh : IsMoment (amplitude f) := hf.symm ▸ (ground_moment ha hb hi).2
  have h₀ := transfer_limit (a := a) (b := b) T (i := i) (r := r) 0
  have h₁ := transfer_limit (a := a) (b := b) T (i := i) (r := r) (pairCharge 0 p)
  change Tendsto (fun m ↦ amplitude (stepMatrix L a b m ^ (T * (m + 1)) *ᵥ f) 0) atTop
    (𝓝 (Real.exp ((T : ℝ) * (𝕄).eigenvalues i) * amplitude f 0)) at h₀
  rw [hh.zero, mul_one] at h₀
  have hc := h₁.eventually_lt (h₀.const_mul c) (by
    change Real.exp _ * amplitude f _ < _
    rw [hf, mul_comm c]
    exact mul_lt_mul_of_pos_left h (Real.exp_pos _))
  filter_upwards [hc, h₀.eventually_const_lt (Real.exp_pos _)] with m hm hm'
  exact lt_of_mul_lt_mul_right
    ((free_end_le ha.le hb m (N := T * (m + 1)) hh.nonneg p).trans_lt hm) hm'.le

end LGT.Ising.Boundary
