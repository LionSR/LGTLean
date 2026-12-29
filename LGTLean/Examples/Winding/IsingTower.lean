/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Variation
import LGTLean.Net.Winding.Scales

/-!
# Many low levels of the even twisted Ising Hamiltonian

The only assumption beyond the couplings and the negative seam is the
second moment on one initial square. For exponent α = 1/1200 the same
choice of γ gives order L^(1/1200) excited eigenstates within
O(L^(-1/600)) of the minimum, at fixed couplings and order.
The estimate holds for every nontrivial choice of seam signs.
For prime or dyadic side lengths one may take γ = 1199/3600 instead.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L] {s : Fin 2 → ℤˣ} {a b d : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- All the local estimates of the spectral test, with no numerical
constants left unspecified. -/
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

/-- **The winding tower in the even spin space.** The transverse field b
enters the form with coefficient b/2. For every side length the eigenvalues
here are those of minus the real matrix of LGTLean, extended to complex
scalars. The scalar shift to the gauge Hamiltonian is handled separately. -/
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
