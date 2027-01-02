/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldBound
import LGTLean.Examples.IsingBoundary.FieldTop

/-!
# The magnetization in a small field under the finite criterion

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`). `fieldDensity L a b u j = L⁻² ⟨v_j, S v_j⟩` is the magnetization per
site in the normalized eigenvector `v_j` of `M_u`.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

If the criterion holds, there is a constant `C` such that on all sufficiently large squares and for
all `u > 0` the lowest energy changes by at most `C L² u²` and the magnetization per site of every
ground state of `−M_u` is at most `C u`. So the magnetization vanishes when first `L → ∞` and then
`u ↓ 0`. The first bound follows from the bound on the traces `tr e^{T M_u}` as `T → ∞`, the second
from it by convexity in `u`.

The convention for the field follows Björnberg, arXiv:1405.6946v2, (1)–(3), with λ = a, δ = b and γ
= u, on periodic squares. The transverse spin is written as a flip, and the additive constants in
`M` do not affect the eigenvectors.

## Main definitions

* `LGT.Ising.Boundary.fieldDensity`: the magnetization per site.

## Main results

* `LGT.Ising.Boundary.exists_field_top_bound`: the bound on the lowest energy.
* `LGT.Ising.Boundary.exists_density_bound`: the bound on the magnetization.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b β u : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal

/-- The magnetization per site `L⁻² ∑_U (∑_x Z_x(U)) v(U)²` in the normalized eigenvector `v` with
index `i` of the matrix `M + u ∑_x Z_x`. -/
def fieldDensity (L : ℕ) [NeZero L] (a b u : ℝ)
    (i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) : ℝ :=
  (∑ U, spinTotal U *
    ((isHermitian_addField (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b)
      spinTotal u).eigenfunction i U) ^ 2) / L ^ 2

/-- For `b > 0` and every real `u`, the largest eigenvalue of `M + u S` is at least that of `M`,
because the magnetization vanishes in the ground state at zero field. -/
theorem top_zero_le_field (hb : 0 < b) {i j : 𝕌}
    (hi : ∀ k, (𝕄).eigenvalues k ≤ (𝕄).eigenvalues i)
    (hj : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues j) :
    (𝕄).eigenvalues i ≤ (ℍ u).eigenvalues j := by
  let v := (𝕄).eigenfunction i
  have hv : ∀ U, v (flipAll U) = v U := (twistedMatrix_top _ a hb hi).2
  have hz : ∑ U, spinTotal U * v U ^ 2 = 0 := by
    have h := sum_flipAll fun U ↦ spinTotal U * v U ^ 2
    simp only [spinTotal_flipAll, hv, neg_mul, sum_neg_distrib] at h
    linarith
  have h := form_le_max _ hj v
  have hn : ∑ U, v U ^ 2 = 1 := sum_eigenfunction_sq a b i
  have hv' : form (periodicMatrix L a b) v = (𝕄).eigenvalues i := top_form _ _
  rw [hn, mul_one, form_addField, hz, mul_zero, add_zero] at h
  exact hv'.ge.trans h

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that the finite criterion holds. There are `C > 0` and
`L₀` such that for `L ≥ L₀` and `u > 0` every eigenvalue of `M_u` is at most `Λ + C L² u²`, where
`Λ` is the largest eigenvalue at zero field. -/
theorem exists_field_top_bound (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (hb : b = -(2 * β)) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (L : ℕ) [NeZero L], M ≤ L →
      let A := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∀ u : ℝ, 0 < u → ∀ i, (∀ k, A.eigenvalues k ≤ A.eigenvalues i) →
        ∀ j, (isHermitian_addField A spinTotal u).eigenvalues j ≤
          A.eigenvalues i + C * L ^ 2 * u ^ 2 := by
  obtain ⟨C, hc, M, R, hc'⟩ := exists_field_bound ha hβ h hb
  refine ⟨C, hc, M, ?_⟩
  intro L _ hl A u hu i hi
  refine top_le_of_traces A (isHermitian_addField A spinTotal u) hi ?_
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with T ht ht'
  have : NeZero T := ⟨ht'.ne'⟩
  exact hc' L T hl ht u hu

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that the finite criterion holds. There are `C > 0` and
`L₀` such that for `L ≥ L₀` and `u > 0` the magnetization per site in every eigenvector for the
largest eigenvalue of `M_u` is at most `C u`. -/
theorem exists_density_bound (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (hb : b = -(2 * β)) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (L : ℕ) [NeZero L], M ≤ L →
      let A := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∀ u : ℝ, 0 < u → ∀ j, (∀ k, (isHermitian_addField A spinTotal u).eigenvalues k ≤
        (isHermitian_addField A spinTotal u).eigenvalues j) → fieldDensity L a b u j ≤ C * u := by
  obtain ⟨C, hc, M, hc'⟩ := exists_field_top_bound ha hβ h hb
  refine ⟨4 * C, by positivity, M, ?_⟩
  intro L _ hl A u hu j hj
  obtain ⟨i, hi⟩ := Finite.exists_max A.eigenvalues
  obtain ⟨k, hk⟩ := Finite.exists_max (isHermitian_addField A spinTotal (2 * u)).eigenvalues
  have hd := field_secant A spinTotal u (2 * u) hk j
  have he := hc' L hl (2 * u) (by positivity) i hi k
  have hf := top_zero_le_field (by linarith : 0 < b) hi hj
  have hp := NeZero.pos L
  rw [fieldDensity, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hu
  linarith only [hd, he, hf]

end LGT.Ising.Boundary
