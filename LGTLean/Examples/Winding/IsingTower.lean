/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Variation
import LGTLean.Net.Winding.Scales

/-!
# Low energy states of the transverse-field Ising model with a twist

Consider the transverse-field Ising Hamiltonian on the torus `(ℤ/L)²` with coupling `a ≥ 0`, field
`b > 0` and antiperiodic boundary conditions in at least one direction; it is minus the matrix
`twistedMatrix (torusSign s) a b`. Let `ψ` be the ground state with energy `E`, and let the
average of the spins over the square of side `⌊L^α⌋` have second moment at least `d > 0` in `ψ`.
Let `α, γ > 0` with `α + 3γ ≤ 1`, and let `γ ≤ α` or `L` be a prime or a power of two. For all `L`
beyond a threshold depending only on `α`, `γ`, `d`, there are at least

`(d/256) L^γ`

orthonormal excited eigenstates, invariant under the global spin flip, with energies at most
`E + 64 (b + 8a) d⁻² L^{-2α}`. For example `α = γ = 1/1200` gives a number of states of order
`L^{1/1200}` in a window of width of order `L^{-1/600}`. Order is a hypothesis.

The signed translates of the average over the square form a family with the properties
`LGT.Winding.TwistedOrbit`, and the general theorem `LGT.Winding.eventually_tower_of_square`
applies.

## Main results

* `LGT.Ising.twistedOrbit_squareSpinMean`: the properties of the translates.
* `LGT.Ising.eventually_twistedMatrix_tower`: the excited states.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L] {s : Fin 2 → ℤˣ} {a b d : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- Let `a ≥ 0`, `b > 0`, `s_μ = -1` and `0 < n ≤ L`, and let the average of the spins over the
square of side `n` have second moment at least `d` in the ground state. Then its signed translates
in the direction `μ` form a twisted orbit: neighbouring amplitudes of the ground state have
quotient at most `1 + 8a/b`, the squared changes under single flips add up to at most `4/n²` for
one translate and to `4/(Ln)` for the averaged change, and neighbouring translates differ by at
most `2/n`. -/
theorem twistedOrbit_squareSpinMean (ha : 0 ≤ a) (hb : 0 < b) (μ : Fin 2) (hs : s μ = -1)
    (hn : 0 < n) (hL : n ≤ L) {i : 𝒮}
    (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i)
    (hd : d ≤ ‖trial (twistedEigenstate (torusSign s) a b i) (squareSpinMean n)‖ ^ 2) :
    TwistedOrbit (twistedEigenstate (torusSign s) a b i) (signedTranslation L μ)
      flipAll (translatedMean μ n) flipSpin L (1 + 8 * a / b)
      (4 / (n : ℝ) ^ 2) (4 / ((L : ℝ) * n)) (2 / n) d where
  unit := norm_twistedEigenstate _ _ _ _
  invariant := twistedEigenstate_signedTranslation μ hs hb hi
  twist := signedTranslation_period μ
  translate := translatedMean_translate μ n
  odd := translatedMean_odd μ n
  bounded := norm_translatedMean_le μ hn
  ordered := by rw [translatedMean_zero]; exact hd
  step := translatedMean_step μ hn hL
  flips := flipSpin_flipSpin
  ratio := twistedEigenstate_ratio_le ha hb hi
  variation := translatedMean_variation μ hn hL
  average_variation := translatedMean_average_variation μ hn hL

/-- **Low energy states of the twisted Ising model.** Let `α, γ, d > 0` with `α + 3γ ≤ 1`. For all
sufficiently large `L`, depending only on `α`, `γ`, `d`, and all `a ≥ 0`, `b > 0`: if the boundary
condition is antiperiodic in some direction, `γ ≤ α` or `L` is a prime or a power of two, and the
average over the square of side `⌊L^α⌋` has second moment at least `d` in the ground state, then
the Hamiltonian `-(twistedMatrix (torusSign s) a b)` has at least `(d/256) L^γ` orthonormal
excited eigenvectors, invariant under the global flip, with energies at most
`64 (b + 8a) d⁻² L^{-2α}` above the ground state energy. -/
theorem eventually_twistedMatrix_tower {α γ : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hα' : α + 3 * γ ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] {a b : ℝ} {s : Fin 2 → ℤˣ},
      0 ≤ a → 0 < b → (γ ≤ α ∨ Nat.Prime L ∨ ∃ t : ℕ, L = 2 ^ t) → (∃ μ, s μ = -1) →
      ∀ (i : (Fin 2 → ZMod L) → ℤ₂),
        (∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
          (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i) →
        d ≤ ‖trial (twistedEigenstate (torusSign s) a b i)
          (squareSpinMean ⌊(L : ℝ) ^ α⌋₊)‖ ^ 2 →
        ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ ((Fin 2 → ZMod L) → ℤ₂)) (e : Fin m → ℝ),
          d / 256 * (L : ℝ) ^ γ ≤ m ∧ Orthonormal ℂ v ∧
          ∀ j, (∀ x, v j (flipAll x) = v j x) ∧
            -(isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i < e j ∧
            e j ≤ -(isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i +
              64 * (b + 8 * a) / d ^ 2 * (L : ℝ) ^ (-(2 * α)) ∧
            toEuclideanLin (-((twistedMatrix (torusSign s) a b).map ((↑) : ℝ → ℂ))) (v j) =
              (e j : ℂ) • v j := by
  filter_upwards [eventually_tower_of_square hγ hα hα' hd] with L h
  obtain ⟨hn, hL, h⟩ := h
  rintro _ a b s ha hb hcases ⟨μ, hμ⟩ i hi ho
  have P := twistedOrbit_squareSpinMean ha hb μ hμ hn hL hi ho
  have heq : 64 * (b + 8 * a) = 128 * (b / 2) * (1 + 8 * a / b) := by
    field_simp
    ring
  rw [heq]
  exact h (half_pos hb) (show 0 < 1 + 8 * a / b by positivity)
    (isFlipHamiltonian_twistedMatrix hb hi) P hcases

end LGT.Ising
