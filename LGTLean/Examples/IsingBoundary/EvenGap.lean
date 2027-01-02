/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Ground

/-!
# The even gap from axial amplitudes of the ground state

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`.

The Fourier transform of a real function `f` of the spins is `amplitude f u = ∑_U chi u U * f U`,
for subsets `u` of `V` (functions `V → ZMod 2`), where `chi u U = ∏_{u x = 1} Z_x(U)`. Under it
multiplication by `Z_x Z_y` becomes translation by the pair `pairCharge x y = δ_x + δ_y`, and `X_x`
becomes multiplication by `(−1)^{u x}`. `boundaryAmplitude f u = amplitude f u / amplitude f 0` is
the transform normalized to `1` at the empty set. If `f` is a ground state this is the correlation
of the spins in `u` at a free end of the imaginary-time evolution, with `f` at the other end.

For `a, b > 0`, if the normalized amplitude of the ground state is at least `m ≥ 0` at all pairs of
sites in a common row or column, then the even gap is at least `a (a/(a + 4b)) m² / (24 L⁶)`. A
lower bound `m/L⁵` for these amplitudes, which is a hypothesis here, gives a gap of order `L⁻¹⁶`.
The elementary bound `m = (a/(a + 4b))^⌊L/2⌋` always holds and gives an explicit gap, exponentially
small in `L`, for all couplings.

The amplitudes are limits of correlation functions of finite ferromagnetic Ising models and satisfy
an eigenvector equation. The result is the Poincaré inequality for the probability on sets of sites
proportional to the square of the amplitudes, combined with the ground state transform.

## Main results

* `LGT.Ising.Boundary.hasEvenGap_of_axis`: the gap from a lower bound `m`.
* `LGT.Ising.Boundary.hasEvenGap_of_axis_polynomial`: the case of the lower bound `m/L⁵`.
* `LGT.Ising.Boundary.hasEvenGap_explicit`: the unconditional bound.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L] {a b m : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `a, b > 0` and `m ≥ 0`. If the normalized amplitude of the ground state is at least `m` at
every pair of sites in a common row or column, then the even gap is at least
`a (a/(a + 4b)) m² / (24 L⁶)`. -/
theorem hasEvenGap_of_axis (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ (x : 𝕍) (μ : Fin 2) (j : ZMod L),
       m ≤ boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j))) :
    HasEvenGap L a b (a * (a / (a + 4 * b)) * m ^ 2 / (24 * (L : ℝ) ^ 6)) := by
  intro j hj
  have heq : j = i := by
    by_contra hn
    exact (twistedMatrix_top (fun _ ↦ 1) a hb hi).1 j hn |>.not_ge (hj i)
  subst j
  intro f hf ho
  have hh := (ground_moment ha hb hi).2
  have he := boundary_eigenvector (L := L) (a := a) (b := b) i
  have hm' := hh.bounds.1.axis hm hp
  let v := (𝕄).eigenfunction i
  have ho' : boundaryAmplitude v ⬝ᵥ amplitude f = 0 := by
    have hc : boundaryAmplitude v = (amplitude v 0)⁻¹ • amplitude v :=
      funext fun _ ↦ div_eq_inv_mul _ _
    change v ⬝ᵥ f = 0 at ho
    rw [hc, smul_dotProduct, amplitude_dot, ho, mul_zero, smul_zero]
  apply (amplitude_form_iff f _).mp
  rw [sub_add_eq_add_sub]
  exact hh.torus_form ha hb.le he hm' (hh.support ha hb.le he hf) ho'

/-- Let `a, b > 0` and `m ≥ 0`. If the normalized amplitude of the ground state is at least `m/L⁵`
at every pair of sites in a common row or column, then the even gap is at least
`a² m² / (24 (a + 4b) L¹⁶)`. -/
theorem hasEvenGap_of_axis_polynomial (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ (x : 𝕍) (μ : Fin 2) (j : ZMod L),
       m / (L : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge x (x + Pi.single μ j))) :
    HasEvenGap L a b (a ^ 2 * m ^ 2 / (24 * (a + 4 * b) * (L : ℝ) ^ 16)) := by
  have hc := hasEvenGap_of_axis ha hb (by positivity) hi hp
  convert hc using 1
  have hL := NeZero.pos L
  field_simp

/-- For all `a, b > 0` and `L ≥ 1` the even gap is at least
`a (a/(a + 4b)) (a/(a + 4b))^(2⌊L/2⌋) / (24 L⁶)`. The bound has the same form in both phases of the
model. -/
theorem hasEvenGap_explicit (L : ℕ) [NeZero L] (ha : 0 < a) (hb : 0 < b) :
    HasEvenGap L a b (a * (a / (a + 4 * b)) * ((a / (a + 4 * b)) ^ (L / 2)) ^ 2 /
      (24 * (L : ℝ) ^ 6)) := by
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  exact hasEvenGap_of_axis ha hb (by positivity) hi
    ((ground_moment ha hb hi).2.axial ha hb.le (boundary_eigenvector i))

end LGT.Ising.Boundary
