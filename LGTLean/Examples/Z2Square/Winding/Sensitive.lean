/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Response
import LGTLean.Examples.Z2Square.Winding.SoftMode
import LGTLean.Examples.Winding.PlaneOrbit

/-!
# Excited levels from functions that few spin flips change

Consider the `ℤ₂` gauge theory `a Σ_e (1 - X_e) - b Σ_p W_p` on the `L × L` torus in a sector
`s ≠ 1` of the values of the two 't Hooft loops, and the ground state `ψ` of the dual Ising model
with the signs `s`. Let `B_{j,k}`, `j, k ∈ ℤ/2L`, be functions of the spins with `|B| ≤ 1`, odd
under the reversal of all spins, such that the two translations shift the indices `j` and `k`.
Assume that

* the flip of one spin changes each `B_{j,k}` by at most `c`;
* for every site and every configuration, the flip at this site changes at most the fraction `q`
  of the functions `B_{j,k}`;
* for every `j, k` the mean number of sites at which a flip changes `B_{j,k}` is at most `m`, in
  the probabilities `|ψ(x)|²`;
* the average of `B_{j,k}` over a square of side `n` of indices has a second moment of at least
  `d > 0`.

Then for `M ≤ R ≤ 2L` with `0 < R² ≤ d n² / 64` the sector contains excited states with the
momenta `p, 2p, …, M p`, and the energy of the `k`-th one exceeds the lowest one by at most
`A k²`,

`A = 2 b c² q m · 32 (2L)² / (d R²)`.

If `n` and `R` are proportional to `L` and `c² q m` is of order `L⁻³`, then `A` is of order `L⁻³`.
The assumptions are hypotheses; they are not derived here.

*Proof.* One Fourier component of `B` has a second moment of at least `d R² / (32 (2L)²)`, and the
mean squared change of it under the flips is at most `c² q m`, by the Cauchy–Schwarz inequality.
Then `LGT.Z2.isSectorProgression_of_joint_mode` applies.

## Main results

* `LGT.Z2.hasSectorProgression_of_sensitive`.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L M n R : ℕ} [NeZero L] {a b d c q m : ℝ} {s : ℤˣ × ℤˣ}
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "ℐ" => ZMod (2 * L)

/-- **Excited levels from functions that few flips change.** Let `B_{j,k}` be odd functions of the
spins, `|B| ≤ 1`, such that the two translations shift the indices. Let a flip change each
`B_{j,k}` by at most `c`, let a flip at a given site change at most the fraction `q` of the
`B_{j,k}`, and let the mean number of sites at which a flip changes `B_{j,k}` be at most `m`. If
the average of `B` over a square of side `n` of indices has a second moment of at least `d`,
`M ≤ R ≤ 2L` and `0 < R² ≤ d n² / 64`, the sector `s` contains excited states with momenta
`p, 2p, …, M p` and energies of at most `A k²` above the lowest one,
`A = 2 b c² q m · 32 (2L)² / (d R²)`. -/
theorem hasSectorProgression_of_sensitive (hb : 0 < b) (hd : 0 < d)
    (μ : Fin 2) (hs : (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (hn : 0 < n) (hR : 0 < R) (hL : R ≤ 2 * L)
    (hsep : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64) (hM : M ≤ R)
    {S : Equiv.Perm 𝒮} (hsp : S = spinTranslation L ![s.2, s.1] (μ + 1))
    (hS : ∀ x, twistedEigenstate (torusSign ![s.2, s.1]) a b i (S x) =
      twistedEigenstate (torusSign ![s.2, s.1]) a b i x)
    (B : ℐ → ℐ → 𝒮 → ℂ)
    (h₁ : ∀ j k x, B j k (signedTranslation L μ x) = B (j + 1) k x)
    (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (hu : ∀ j k x, B j k (flipAll x) = -B j k x) (hB : ∀ j k x, ‖B j k x‖ ≤ 1)
    (hchange : ∀ j k p x, ‖B j k (flipSpin p x) - B j k x‖ ≤ c)
    (hq : 0 ≤ q) (hsite : ∀ p x, (𝔼 j, 𝔼 k,
      if B j k (flipSpin p x) = B j k x then (0 : ℝ) else 1) ≤ q)
    (hm : 0 ≤ m) (hcount : ∀ j k, ∑ p, ∑ x,
      ‖twistedEigenstate (torusSign ![s.2, s.1]) a b i x‖ ^ 2 *
        (if B j k (flipSpin p x) = B j k x then (0 : ℝ) else 1) ≤ m)
    (ho : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i)
      (spatialWindow n B 0 0)‖ ^ 2) :
    HasSectorProgression L a b s M
      (2 * b * (c ^ 2 * q * m) /
        (d * (R : ℝ) ^ 2 / (32 * ((2 * L : ℕ) : ℝ) ^ 2))) := by
  have hsize : 0 < 2 * L := hR.trans_le hL
  let ψ := twistedEigenstate (torusSign ![s.2, s.1]) a b i
  have ht := twistedEigenstate_signedTranslation μ hs hb hi
  obtain ⟨p, hp, hpos⟩ := exists_ordered_mode hn hR hL hsep
    (norm_twistedEigenstate _ _ _ _) ht hS h₁ h₂ hB ho
  let f := planeMode (spatialWindow n B) p
  let z := ZMod.stdAddChar p.1
  have hf (x) : f (signedTranslation L μ x) = z * f x :=
    mode_translate (transverse_translate (window_translate₁ n h₁) p.2) p.1 x
  have hz : z ^ L = -1 := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! h
      have hh : 0 < ‖trial ψ f‖ ^ 2 := lt_of_lt_of_le (by positivity) hpos
      rw [norm_trial_sq] at hh
      simp [h] at hh
    have hg (x) : f (flipAll x) = -f x := by
      simp only [f, planeMode, mode, spatialWindow, hu, expect_neg_distrib, mul_neg]
    have h := perm_iterate hf L x
    rw [signedTranslation_period, hg] at h
    exact mul_right_cancel₀ hx (by rw [← h, neg_one_mul])
  have hz' : (M : ℝ) * ‖z - 1‖ < 2 := by
    have h : 2 * (R : ℝ) * ‖z - 1‖ < 1 := (mem_shortArc p.1).mp (mem_product.mp hp).1
    have hl : (M : ℝ) * ‖z - 1‖ ≤ (R : ℝ) * ‖z - 1‖ := by gcongr
    linarith
  have hg (x) : f (spinTranslation L ![s.2, s.1] (μ + 1) x) = ZMod.stdAddChar p.2 * f x := by
    rw [← hsp]
    exact transverse_eigen (window_translate₂ n h₂) p.2 p.1 x
  refine ⟨μ, z, ZMod.stdAddChar p.2, ?_⟩
  refine isSectorProgression_of_joint_mode hb (by positivity) (by positivity) μ hs hi
    (AddChar.norm_apply _ _) hz hz' hf (AddChar.norm_apply _ _) hg hpos
    (planeMode_window_response hn p ?_)
  have h := response_le_of_sensitive (ψ := ψ) (τ := flipSpin)
    (fun jk : ℐ × ℐ ↦ B jk.1 jk.2) hq (fun jk ↦ hchange jk.1 jk.2)
    (fun p x ↦ by rw [← univ_product_univ, expect_product]; exact hsite p x)
    (fun jk ↦ hcount jk.1 jk.2)
  simpa only [← univ_product_univ, expect_product] using h

end LGT.Z2
