/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ThresholdThree
import LGTLean.Models.YangMills.ModesThree
import LGTLean.Net.ParityForms

/-!
# The second-order energies of an `SU(3)` glueball relative to rest

*Setting.* For `SU(3)` on the lattice `ℤ^D` with the Hamiltonian
`a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, `β` real, the one-glueball states at the momentum `k` have a
matrix indexed by the plane and the orientation of a plaquette. Its expansion in `β` through the
second order, `blochThree a β k`, is the direct sum of the even and the odd part under reversal of
the orientation, `evenThree` and `oddThree`, indexed by the planes `μ < ν` (`FourierThree.lean`).
Each is a constant, `evenCenter` or `oddCenter`, plus a multiple of `B Bᴴ`, where `B` has one column
for every direction of a link.

Let `D ≥ 2`, `a > 0`, `β ≤ 0` and `|β| D ≤ a`. The least eigenvalue over all momenta is then
`evenThreshold`, at `k = 0` with the constant vector as eigenvector. For a vector `v` on the
oriented planes let `X(k, v) = Re ⟨v, (blochThree a β k - evenThreshold) v⟩` (`modelExcessThree`),
let `w = (11/612) β² / a` (`weightThree`) and `Δ(k) = ∑_μ (2 - 2 cos k_μ)`. Then

* `w (2 - 2/D) Δ(k) ‖v‖² ≤ X(k, v)`,
* `w ∑_{i,j} |v_i - v_j|² ≤ (D - 1) X(k, v)`.

So the energy above rest bounds both the momentum and the deviation of `v` from a constant, which
permits error estimates relative to this energy, down to `k = 0`. The least odd energy exceeds the
least even one by at least `|β|`, and `8 D w ≤ |β|`.

## Main definitions

* `LGT.YangMills.weightThree`, `LGT.YangMills.modelExcessThree`: the numbers `w` and `X(k, v)`.

## Main results

* `LGT.YangMills.modelExcessThree_lower`, `LGT.YangMills.modelExcessThree_spread`: the two bounds.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

/-- The number `(11/612) β² / a`, which is the negative of the coefficient `evenHopping` of the
matrix `B Bᴴ` in the even part. -/
def weightThree (a β : ℝ) := 11 / 612 * scaleThree a β

theorem weightThree_nonneg (ha : 0 < a) (β : ℝ) : 0 ≤ weightThree a β := by
  unfold weightThree scaleThree
  positivity

theorem weightThree_pos (ha : 0 < a) (hβ : β ≠ 0) : 0 < weightThree a β := by
  unfold weightThree scaleThree
  positivity

/-- For `D ≥ 2` the energy of an even vector above `evenThreshold` is `weightThree` times
`8 (D - 1) ‖v‖² - ‖B₊ᴴ v‖²` (`waveDeficit`). -/
theorem evenThree_deficit (hD : 2 ≤ D) (a β : ℝ) (k : Fin D → ℝ) (v : Plane D → ℂ) :
    formRe (evenThree a β fun μ ↦ k μ) v - evenThreshold D a β * normSqSum v =
      weightThree a β * waveDeficit k v := by
  rw [evenThree_factor, formRe_affineGram, evenThreshold_eq (by omega),
    Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, waveDeficit, weightThree, evenHopping]
  ring

/-- For `D ≥ 2`, `a > 0`, `β ≤ 0` and `|β| D ≤ a`, the least odd energy exceeds the least even one
by at least `|β|`, and `8 D · weightThree ≤ |β|`. -/
theorem even_odd_separation (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) :
    8 * D * weightThree a β ≤ |β| ∧ |β| ≤ oddCenter D a β - evenThreshold D a β := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have h : scaleThree a β * D ≤ |β| := by
    rw [scaleThree, div_mul_eq_mul_div, div_le_iff₀ ha, ← sq_abs, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsm (abs_nonneg _)
  have hx : 0 ≤ scaleThree a β := by unfold scaleThree; positivity
  constructor
  · rw [weightThree]
    linarith [abs_nonneg β]
  · rw [oddCenter, evenThreshold, massCoefficientThree]
    rw [abs_of_nonpos hβ] at h ⊢
    linarith [mul_le_mul_of_nonneg_right hd hx]

/-- For `D ≥ 2`, at `k = 0`, the constant vector is an eigenvector of `blochThree` with the
eigenvalue `evenThreshold`. -/
theorem blochThree_constant (hD : 2 ≤ D) (a β : ℝ) :
    blochThree a β (0 : Fin D → ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (evenThreshold D a β : ℂ) • (fun _ ↦ 1) :=
  parityLift_constant _ (evenThree_zero_mulVec (by omega) a β)

/-- The energy `Re ⟨v, blochThree a β k v⟩ - evenThreshold · ‖v‖²` of a vector above the least even
energy at rest. -/
def modelExcessThree (a β : ℝ) (k : Fin D → ℝ) (v : Plane D × Bool → ℂ) :=
  formRe (blochThree a β fun μ ↦ k μ) v - evenThreshold D a β * normSqSum v

/-- For `D ≥ 2`, `a > 0`, `β ≤ 0` and `|β| D ≤ a`, twice the energy above rest is at least
`weightThree` times the deficit of the even components of `v` plus `8 D` times the squared norm of
its odd components (sum and difference over the two orientations). -/
theorem modelExcessThree_parity (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Plane D × Bool → ℂ) :
    weightThree a β * (waveDeficit k (paritySum v) + 8 * D * normSqSum (parityDiff v)) ≤
      2 * modelExcessThree a β k v := by
  have hgap := even_odd_separation hD ha hβ hsm
  have ho : oddCenter D a β * normSqSum (parityDiff v) ≤
      formRe (oddThree a β fun μ ↦ k μ) (parityDiff v) := oddThree_form_ge ha β k _
  have h1 := mul_le_mul_of_nonneg_right (hgap.1.trans hgap.2) (normSqSum_nonneg (parityDiff v))
  have h2 := congrArg (fun x ↦ evenThreshold D a β * x) (parity_norm v)
  rw [modelExcessThree, blochThree, mul_sub, formRe_parityLift]
  linarith [evenThree_deficit hD a β k (paritySum v)]

/-- For `D ≥ 2`, `a > 0`, `β ≤ 0` and `|β| D ≤ a`, the energy above rest is at least
`weightThree · (2 - 2/D) · ∑_μ (2 - 2 cos k_μ) · ‖v‖²`, for all vectors, even or odd. -/
theorem modelExcessThree_lower (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Plane D × Bool → ℂ) :
    weightThree a β * (waveSlope D * laplaceWave k) * normSqSum v ≤ modelExcessThree a β k v := by
  have h1 := laplace_le_waveDeficit hD k (paritySum v)
  have h2 : waveSlope D * laplaceWave k ≤ 8 * D := by
    have h3 := mul_le_mul_of_nonneg_right (waveSlope_le D) (laplaceWave_nonneg k)
    linarith [laplaceWave_le k]
  have h3 := mul_le_mul_of_nonneg_right h2 (normSqSum_nonneg (parityDiff v))
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) (weightThree_nonneg ha β)
  rw [← mul_add, parity_norm] at h4
  linarith [h4.trans (modelExcessThree_parity hD ha hβ hsm k v)]

/-- **Poincaré inequality**: for `D ≥ 2`, `a > 0`, `β ≤ 0` and `|β| D ≤ a`,
`weightThree · ∑_{i,j} |v_i - v_j|² ≤ (D - 1) X(k, v)`, where the sum runs over all pairs of
oriented planes and `X(k, v)` is the energy above rest. -/
theorem modelExcessThree_spread (hD : 2 ≤ D) (ha : 0 < a) (hβ : β ≤ 0)
    (hsm : |β| * D ≤ a) (k : Fin D → ℝ) (v : Plane D × Bool → ℂ) :
    weightThree a β * spreadSq v ≤ (D - 1 : ℝ) * modelExcessThree a β k v := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hn : 2 * (Fintype.card (Plane D) : ℝ) = D * (D - 1 : ℝ) :=
    two_mul_card_pairIndex_real (by omega)
  have h1 := spread_le_waveDeficit hD k (paritySum v)
  have h2 : 2 * spreadSq v ≤ (D - 1 : ℝ) *
      (waveDeficit k (paritySum v) + 8 * D * normSqSum (parityDiff v)) := by
    rw [parity_spread, hn]
    linarith [mul_nonneg (show 0 ≤ (D : ℝ) * (D - 1) by nlinarith)
      (normSqSum_nonneg (parityDiff v))]
  have h3 := mul_le_mul_of_nonneg_left h2 (weightThree_nonneg ha β)
  have h4 := mul_le_mul_of_nonneg_left (modelExcessThree_parity hD ha hβ hsm k v)
    (by linarith : 0 ≤ (D : ℝ) - 1)
  linarith

end LGT.YangMills

end
