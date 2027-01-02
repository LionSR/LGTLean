/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ProductCount
import LGTLean.Examples.IsingBoundary.PhysicalCount

/-!
# Multiplicative lower bounds for the physical sector

A product comparison on the absolute Gram entries and persistence
of a family of sign-valued even tests give an explicit count of
physical excitations with both electric fluxes trivial. Only the
static Gram entries and the two-time autocorrelations are inputs.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b k g α θ t : ℝ} {D Y : Type}
  [Fintype D] [Fintype Y] [Nonempty Y]

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- A position is chosen in each cell. The comparison kernels B
may depend on the cell. -/
theorem hasSectorTower_of_products (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (F : (D → Y) → 𝕌 → ℝ) (B : D → Y → Y → ℝ)
    (he : ∀ x U, F x (flipAll U) = F x U) (hf : ∀ x U, F x U ^ 2 = 1)
    (hB : ∀ j x y, 0 ≤ B j x y)
    (hrow : ∀ j x, ∑ y, B j x y ≤ Fintype.card Y * θ)
    (hgram : ∀ x y, |∑ U, F x U * F y U * (𝕄).eigenfunction i U ^ 2| ≤
      ∏ j, B j (x j) (y j))
    (ht : 0 ≤ t) (ha : ∀ x, α ^ Fintype.card D ≤ groundTwo L a b i t (F x) (F x))
    (hθ : 0 < θ) (hk : (k + 1) * θ ^ Fintype.card D ≤
      α ^ Fintype.card D - Real.exp (-(g * t))) :
    HasSectorTower L a b 1 k g := by
  obtain ⟨m, v, e, h⟩ := exists_even_resolution (L := L) a b
  let z x U := F x U * (𝕄).eigenfunction i U
  have he' (x U) : z x (flipAll U) = z x U := by
    unfold z
    rw [he, (twistedMatrix_top _ a hb hi).2]
  have hw (x) := weighted_coeff (𝕄) (v := v) (e := e) (he := h.eigen)
    (f := z x) (hf := h.expand _ (he' x))
  refine tower_of_real hb hi h ((mul_le_mul_iff_left₀ (pow_pos hθ _)).mp (hk.trans
    (count_product_spectrum z B v e hB hrow ?_ ?_ (h.level_le hi) ?_ ht g ?_)))
  · intro x y
    refine le_trans (le_of_eq ?_) (hgram x y)
    exact congrArg abs (sum_congr rfl fun U _ ↦ by unfold z; ring)
  · intro j
    simpa [sq] using h.orthogonal j j
  · intro x
    have hu := hw x (fun _ ↦ 1)
    simp only [one_mul, ← (𝕄).sum_sq] at hu
    rw [← hu]
    simp only [z, mul_pow, hf, one_mul]
    exact sum_eigenfunction_sq a b i
  intro x
  refine (ha x).trans_eq ?_
  unfold groundTwo
  simp only [← sq]
  exact hw x (fun r ↦ Real.exp (t * (r - (𝕄).eigenvalues i)))

/-- An exponential count, at least `2^|D| - 2`, when the lower bound on
the two-time correlation per cell is at least twice the bound on the
mean Gram row sum. The alphabet `Y` is arbitrary. The two losses allow
for the high-energy tail and the ground state. -/
theorem hasSectorTower_exponential (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (F : (D → Y) → 𝕌 → ℝ) (B : D → Y → Y → ℝ)
    (he : ∀ x U, F x (flipAll U) = F x U) (hf : ∀ x U, F x U ^ 2 = 1)
    (hB : ∀ j x y, 0 ≤ B j x y)
    (hrow : ∀ j x, ∑ y, B j x y ≤ Fintype.card Y * θ)
    (hgram : ∀ x y, |∑ U, F x U * F y U * (𝕄).eigenfunction i U ^ 2| ≤
      ∏ j, B j (x j) (y j))
    (ht : 0 ≤ t) (ha : ∀ x, α ^ Fintype.card D ≤ groundTwo L a b i t (F x) (F x))
    (hθ : 0 < θ) (hc : 2 * θ ≤ α)
    (hg : -(g * t) ≤ Fintype.card D * Real.log θ) :
    HasSectorTower L a b 1 (2 ^ Fintype.card D - 2) g := by
  refine hasSectorTower_of_products hb hi F B he hf hB hrow hgram ht ha hθ ?_
  have h₁ := Real.exp_le_exp.mpr hg
  rw [Real.exp_natCast_mul, Real.exp_log hθ] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) hc (Fintype.card D)
  rw [mul_pow] at h₂
  linarith only [h₁, h₂]

end LGT.Z2
