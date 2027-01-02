/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochKernel

/-!
# Analytic families of matrices with a given spectrum at each momentum

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

For hopping matrices on a sequence of growing tori, the limit of the Bloch matrices is known only at
real momenta. This file defines what it means for a family `N` of matrices on `ℂ^D` to have such a
limit as its restriction to `ℝ^D`, and for a holomorphic periodic family to have the characteristic
polynomials of a given family `M` at all real momenta. It also rewrites `blochMatrix t k - u` as a
Fourier sum `torusSum` of the matrix with the energy `u` subtracted, the form in which the limit is
taken.

## Main definitions

* `LGT.hoppingAtOrigin`: the entries `t (0, q) (z, q')` minus `u` on the diagonal.
* `LGT.IsBlochRepresentative`: `N` is holomorphic, periodic, Hermitian at real momenta and has the
  characteristic polynomials of `M`.
* `LGT.IsHoppingLimit`: `N` is the limit of the Bloch matrices, with an energy `u i` subtracted, at
  converging torus momenta.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D L : ℕ} {Q : Type*} [DecidableEq Q]

/-- The entries of the hopping matrix from the origin with the energy `u` subtracted: the number
`t (0, q) (z, q') - u δ_{(0, q), (z, q')}`. -/
def hoppingAtOrigin (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ)
    (u : ℝ) (q q' : Q) (z : Fin D → ZMod L) :=
  t (0, q) (z, q') - if (0, q) = (z, q') then (u : ℂ) else 0

/-- If `t - (u + v)` has the exponential bound `K e^{-dist/4}`, then the entries with `u` subtracted
have the bound `(|K| + |v|) e^{-dist/4}`. -/
theorem hoppingAtOrigin_le {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    {u v K : ℝ} (h : ∀ i j, ‖t i j - if i = j then ((u + v : ℝ) : ℂ) else 0‖ ≤
      K * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)))
    (q q' : Q) (z : Fin D → ZMod L) :
    ‖hoppingAtOrigin t u q q' z‖ ≤ (|K| + |v|) *
      Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist z 0)) := by
  have h1 := h (0, q) (z, q')
  rw [one_div_mul_eq_div (4 : ℝ), SimpleGraph.dist_comm]
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)
  by_cases he : ((0, q) : (Fin D → ZMod L) × Q) = (z, q')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp only [ite_true, SimpleGraph.dist_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero,
      mul_one, Complex.ofReal_add, hoppingAtOrigin] at h2 ⊢
    exact le_trans (by rw [sub_add_eq_sub_sub, sub_add_cancel])
      ((norm_add_le (t (0, q) (0, q) - (u + (v : ℂ))) (v : ℂ)).trans
        (add_le_add h2 (by simp)))
  · rw [hoppingAtOrigin, ite_eq_right he]
    rw [ite_eq_right he] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (Real.exp_pos _).le)

/-- For a translation invariant matrix and a torus momentum `k`, the Fourier sum of the entries with
`u` subtracted is `blochMatrix t k - u`. -/
theorem torusSum_hoppingAtOrigin [NeZero L]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    (ht : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')) (u : ℝ)
    {k : Fin D → ℂ} (hk : IsTorusMomentum L k) (q q' : Q) :
    torusSum (P := L) (periodLift (hoppingAtOrigin t u) q q') k =
      (blochMatrix t k - (u : ℂ) • 1) q q' := by
  obtain ⟨χ, hχ⟩ := hk
  rw [Matrix.sub_apply, blochMatrix_eq_of_addChar t hχ,
    ← Equiv.sum_comp (Equiv.neg (Fin D → ZMod L))]
  have hshift (z : Fin D → ZMod L) : t (-z, q) (0, q') = t (0, q) (z, q') := by
    simpa using (ht z (-z) q 0 q').symm
  simp only [torusSum, periodLift_minRep, ← addChar_eq_exp_momentumPairing hχ,
    hoppingAtOrigin, mul_sub, sum_sub_distrib, Equiv.neg_apply, neg_neg, hshift, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

variable [Fintype Q]

/-- The family `N` represents the spectra of the family `M`: its entries are analytic for
`∑_μ |Im k_μ| < 1/4`, it has the period `2π` in each momentum, and at real momenta it is Hermitian
and has the characteristic polynomial of `M`. -/
structure IsBlochRepresentative (M N : (Fin D → ℂ) → Matrix Q Q ℂ) : Prop where
  /-- The entries are analytic in the strip of width `1/4`. -/
  analytic : ∀ q q', AnalyticOnNhd ℂ (fun k ↦ N k q q') (momentumStrip (1 / 4))
  /-- The family has the period `2π` in every momentum. -/
  periodic : ∀ k (n : Fin D → ℤ), N (fun μ ↦ k μ + 2 * Real.pi * n μ) = N k
  /-- The matrices at real momenta are Hermitian. -/
  hermitian : ∀ k : Fin D → ℝ, (N fun μ ↦ k μ).IsHermitian
  /-- At real momenta the characteristic polynomials of `N` and `M` agree. -/
  charpoly : ∀ k : Fin D → ℝ, (N fun μ ↦ k μ).charpoly = (M fun μ ↦ k μ).charpoly

/-- The family `N` is the limit of the Bloch matrices of `t i`, with the energy `u i` subtracted: if
`k' i` are momenta of the tori of period `P i` with the limit `k`, then
`blochMatrix (t i) (k' i) - u i` converges to `N k` along the filter `l`. -/
def IsHoppingLimit {I : Type*} (l : Filter I) (P : I → ℕ) [∀ i, NeZero (P i)]
    (t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ)
    (u : I → ℝ) (N : (Fin D → ℂ) → Matrix Q Q ℂ) : Prop :=
  ∀ {k : Fin D → ℝ} {k' : I → Fin D → ℝ},
    (∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ)) → Tendsto k' l (𝓝 k) →
      Tendsto (fun i ↦ blochMatrix (t i) (fun μ ↦ k' i μ) - (u i : ℂ) • 1)
        l (𝓝 (N fun μ ↦ k μ))

end LGT

end
