/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Symmetry

/-!
# The even gap from amplitudes at even axial distances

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

Suppose that for a ground state the normalized amplitude at the pair `{0, 2r e₁}` is at least `c`,
for all `r ≥ 1` with `4r + 1 ≤ L`, where `c ≤ 1`. Then the amplitude at every pair in a common row
or column is at least `c (a/(a + 4b))²`. By the symmetries of the square such a pair may be replaced
by `{0, j e₁}` with `0 ≤ j ≤ L/2`; then `j` differs by at most two steps from an even number `2r`
with `4r + 1 ≤ L` or from zero, and each step costs a factor `a/(a + 4b)`, the lower bound for
nearest neighbours. A lower bound `c/r⁵` therefore gives an even gap of order `L⁻¹⁶`.

## Main results

* `LGT.Ising.Boundary.axis_of_constant_face`: the bound for all axial pairs.
* `LGT.Ising.Boundary.axis_of_face`: the version for the lower bounds `c/r⁵`.
* `LGT.Ising.Boundary.hasEvenGap_of_face`: the consequence for the even gap.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L] {a b c : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `a, b > 0` and `c ≤ 1`. If the normalized amplitude of the ground state at `{0, 2r e₁}` is
at least `c` for all `r ≥ 1` with `4r + 1 ≤ L`, then at every pair of sites in a common row or
column it is at least `c (a/(a + 4b))²`. -/
theorem axis_of_constant_face (ha : 0 < a) (hb : 0 < b) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L))))
    (x : 𝕍) (μ : Fin 2) (j : ZMod L) :
    c * (a / (a + 4 * b)) ^ 2 ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j)) := by
  let h := boundaryAmplitude ((𝕄).eigenfunction i)
  have hh : IsMoment h := (ground_moment ha hb hi).2
  let d := a / (a + 4 * b)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity : 0 < a + 4 * b)).mpr (by linarith)
  have hL : 1 ≤ L := Nat.one_le_of_lt (NeZero.pos L)
  have hs (x : 𝕍) (n : ℕ) (hn : n ≤ L / 2) :
      c * d ^ 2 ≤ h (pairCharge x (x + Pi.single μ (n : ZMod L))) := by
    let r := min (n / 2) ((L - 1) / 4)
    let t := n - 2 * r
    have ht : t ≤ 2 := by unfold t r; omega
    have hn' : 2 * r + t = n := by unfold t r; omega
    have hr : 4 * r + 1 ≤ L := by unfold r; omega
    let y := x + Pi.single μ ((2 * r : ℕ) : ZMod L)
    have h₁ : c ≤ h (pairCharge x y) := by
      by_cases hz : r = 0
      · have hy : y = x := by simp [y, hz]
        rw [hy, pair_self, hh.zero]
        exact hc'
      have hr' : 1 ≤ r := by omega
      unfold y h
      rw [boundary_pair_axis ha hb hi]
      exact hp r hr' hr
    have h₂ : d ^ 2 ≤ h (pairCharge y (y + Pi.single μ (t : ZMod L))) :=
      (pow_le_pow_of_le_one hd.le hd' ht).trans
        (hh.axial_nat ha hb.le (boundary_eigenvector i) y μ t)
    have h₃ := (mul_le_mul h₁ h₂ (sq_nonneg d) (hh.nonneg _)).trans (hh.bounds.1.2 _ _)
    rw [pair_add] at h₃
    have hy : y + Pi.single μ (t : ZMod L) = x + Pi.single μ (n : ZMod L) := by
      rw [← hn', Nat.cast_add, Pi.single_add, ← add_assoc]
    rw [hy] at h₃
    exact h₃
  by_cases hj : j.val ≤ L / 2
  · simpa only [ZMod.natCast_zmod_val] using hs x j.val hj
  have hn : j ≠ 0 := by rintro rfl; simp at hj
  have hk : (-j).val ≤ L / 2 := by rw [ZMod.neg_val, ite_eq_right hn]; omega
  have hh' := hs (x + Pi.single μ j) (-j).val hk
  rw [ZMod.natCast_zmod_val, add_assoc x, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero,
    pair_comm] at hh'
  exact hh'

/-- Let `a, b > 0` and `0 ≤ c ≤ 1`. If the normalized amplitude of the ground state at `{0, 2r e₁}`
is at least `c/r⁵` for all `r ≥ 1` with `4r + 1 ≤ L`, then at every pair of sites in a common row or
column it is at least `c (a/(a + 4b))²/L⁵`. -/
theorem axis_of_face (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c / (r : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L))))
    (x : 𝕍) (μ : Fin 2) (j : ZMod L) :
    c * (a / (a + 4 * b)) ^ 2 / (L : ℝ) ^ 5 ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j)) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hh : c / (L : ℝ) ^ 5 ≤ 1 :=
    (div_le_one (by positivity)).mpr (hc'.trans (one_le_pow₀ hl))
  rw [← div_mul_eq_mul_div]
  refine axis_of_constant_face ha hb hh hi ?_ x μ j
  intro r hr hr'
  exact (div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega : r ≤ L)) _)).trans
    (hp r hr hr')

/-- Let `a, b > 0` and `0 ≤ c ≤ 1`. If the normalized amplitude of the ground state at `{0, 2r e₁}`
is at least `c/r⁵` for all `r ≥ 1` with `4r + 1 ≤ L`, then the even gap is at least
`a² (c (a/(a + 4b))²)² / (24 (a + 4b) L¹⁶)`. -/
theorem hasEvenGap_of_face (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c / (r : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L)))) :
    HasEvenGap L a b (a ^ 2 * (c * (a / (a + 4 * b)) ^ 2) ^ 2 /
      (24 * (a + 4 * b) * (L : ℝ) ^ 16)) :=
  hasEvenGap_of_axis_polynomial ha hb (by positivity) hi (axis_of_face ha hb hc hc' hi hp)

end LGT.Ising.Boundary
