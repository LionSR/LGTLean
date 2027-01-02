/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ProductCount
import LGTLean.Examples.IsingBoundary.PhysicalCount

/-!
# Exponentially many low energy states from observables of product form

The ℤ₂ lattice gauge theory on the `L × L` torus has the Hamiltonian `a ∑_ℓ (1 − X_ℓ) − b ∑_p W_p`,
the sums being over links and plaquettes (`(couplings a b).interaction.hamiltonian`). The space
`chargeClass L 1 1` consists of the states without static charges on which the 't Hooft loops along
both noncontractible cycles act as `1`; it is called the untwisted sector.
`HasSectorTower L a b 1 k g` says that the gauge theory has, in the untwisted sector, at least `k`
orthonormal eigenstates with energies above the lowest energy `E₀` of this sector and at most
`E₀ + g`.

On the untwisted sector the gauge Hamiltonian is unitarily equivalent, up to an additive constant,
to the transverse-field Ising Hamiltonian `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)` of the
periodic square `(ℤ/L)²` on functions that are even under the flip of all spins.
`periodicMatrix L a b` is the matrix `M = −H`. For a normalized ground state `v` with energy `E₀`,
`groundTwo L a b i J Φ Ψ = ⟨Φ v, e^{−J (H − E₀)} Ψ v⟩` is the correlation at imaginary time
separation `J`, where `i` is the index of `v` in the eigenbasis of `M`.

Let `D` be a finite set of cells and `Y` a finite set of positions. For each `x : D → Y` let `F_x`
be a function of the dual spins with values `±1`, even under the flip of all spins. Let `θ > 0` and
`t ≥ 0`, and suppose that `|⟨F_x v, F_y v⟩| ≤ ∏_{j ∈ D} B_j(x_j, y_j)` with kernels `B_j ≥ 0` whose
row sums are at most `|Y| θ`, and that the autocorrelation of every `F_x` at time separation `t` is
at least `α^|D|`. Then the gauge theory has at least `k` states in the untwisted sector with
energies in `(E₀, E₀ + g]` if `(k + 1) θ^|D| ≤ α^|D| − e^{−gt}`. If `α ≥ 2θ` and `e^{−gt} ≤ θ^|D|`,
this holds for `k = 2^|D| − 2`. The bounds on the correlations are hypotheses.

## Main results

* `LGT.Z2.hasSectorTower_of_products`: the lower bound on the number of states.
* `LGT.Z2.hasSectorTower_exponential`: the exponential lower bound.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b k g α θ t : ℝ} {D Y : Type}
  [Fintype D] [Fintype Y] [Nonempty Y]

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `b > 0`, `t ≥ 0`, `θ > 0`, and let `v` be the dual ground state. For each `x : D → Y` let
`F_x` be an even function of the dual spins with values `±1`, such that
`|⟨F_x v, F_y v⟩| ≤ ∏_j B_j(x_j, y_j)`, where `B_j ≥ 0` has row sums at most `|Y| θ`, and such that
the autocorrelation of `F_x` at time separation `t` is at least `α^|D|`. If
`(k + 1) θ^|D| ≤ α^|D| − e^{−gt}`, then the gauge theory has at least `k` states in the untwisted
sector with energies in `(E₀, E₀ + g]`. -/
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

/-- Under the same hypotheses on the functions `F_x`, if `α ≥ 2θ` and `e^{−gt} ≤ θ^|D|`, then the
gauge theory has at least `2^|D| − 2` states in the untwisted sector with energies in
`(E₀, E₀ + g]`. -/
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
