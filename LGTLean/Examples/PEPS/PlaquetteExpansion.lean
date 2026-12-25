/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementWilson
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The first correction of a plaquette in a weakly entangled `SU(2)` state

Zohar, Wahl, Burrello and Cirac expand their pure gauge state for small `z` on one plaquette `P` as
`Ω + (z⁴/4) 𝒲 Ω + (z⁴/4) 𝒲† Ω + …`, where `𝒲` is the Wilson loop of the plaquette in the fundamental
representation, and find `⟨𝒲⟩ ≈ z⁴/2`.

**Local fix (the Wilson loop and its adjoint):** for `SU(2)` the Wilson loop of a path and that of
the reversed path are the same operator, since the trace of a matrix of determinant one of size two
is that of its inverse. The two printed corrections are one state. If both are kept, the expectation
value to first order is `z⁴`, and not the printed `z⁴/2`, which belongs to `Ω + (z⁴/4) 𝒲 Ω`. See
`docs/paper-gaps/zwbc16_plaquette_expansion.tex`.

The coefficient `z⁴/4` itself is derived in `LGTLean/Examples/PEPS/PlaquetteCoefficient.lean`.

Source: arXiv:1607.08115 (`SU2PEPS.tex`), lines 1572–1582.

## Main results

* `LGT.PlaquetteExpansion.wilsonLoop_reverse` — the Wilson loops of a path and of its reverse agree
  for a representation by matrices of size two and determinant one.
* `LGT.PlaquetteExpansion.inner_two_corrections`, `LGT.PlaquetteExpansion.inner_one_correction` —
  the expectation values of a symmetric operator `W` with `⟨Ω, W Ω⟩ = 0`, `‖W Ω‖ = 1` in
  `Ω + a W Ω + a W Ω` and in `Ω + a W Ω`.
-/

open scoped TensorProduct InnerProductSpace

namespace LGT

namespace PlaquetteExpansion

/-- The trace of a matrix of size two and determinant one is that of its inverse. -/
theorem trace_inv {𝕜 : Type*} [CommRing 𝕜] {A B : Matrix (Fin 2) (Fin 2) 𝕜} (hA : A.det = 1)
    (hAB : A * B = 1) : B.trace = A.trace := by
  have h : B = A.adjugate := by
    have h1 := congrArg (A.adjugate * ·) hAB
    simpa [← mul_assoc, Matrix.adjugate_mul, hA] using h1
  rw [h, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  exact add_comm _ _

section Loop

open GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Finite V] [Finite E] {D : G →* Matrix (Fin 2) (Fin 2) 𝕜} {XM : V → Type*}
  (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- **For `SU(2)` the Wilson loop of the reversed path is the Wilson loop**, on every lattice, with
any matter and for every representation by matrices of size two and determinant one. By
`LGT.GaugeSystem.isAdjoint_wilsonLoop` the former is the adjoint of the latter. Source:
arXiv:1607.08115, lines 1572–1576. -/
theorem wilsonLoop_reverse (hD : ∀ g, (D g).det = 1) {x : V} (p : Λ.Path x x) :
    (system Λ matter).wilsonLoop p.reverse = (system Λ matter).wilsonLoop p := by
  refine (tensorBasisBasis 𝕜 XM fun _ : E ↦ G).ext fun m ↦ ?_
  rw [tensorBasisBasis_apply, wilsonLoop_tensorBasis, wilsonLoop_tensorBasis,
    Lattice.Path.holonomy_reverse]
  congr 1
  exact trace_inv (hD _) (by rw [← map_mul, mul_inv_cancel, map_one])

end Loop

section Expectation

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {W : 𝓗 →ₗ[ℂ] 𝓗}
  (hW : W.IsSymmetric) {Ω : 𝓗} (h0 : ⟪Ω, W Ω⟫_ℂ = 0) (h1 : ⟪W Ω, W Ω⟫_ℂ = 1) (a : ℝ)
include hW h0 h1

/-- In `Ω + a W Ω` the expectation value of `W` is `2a` to first order. Source: arXiv:1607.08115,
lines 1578–1581, with `a = z⁴/4`. -/
theorem inner_one_correction :
    ⟪Ω + (a : ℂ) • W Ω, W (Ω + (a : ℂ) • W Ω)⟫_ℂ = 2 * a + a ^ 2 * ⟪W Ω, W (W Ω)⟫_ℂ := by
  have h2 : ⟪Ω, W (W Ω)⟫_ℂ = 1 := by rw [← hW, h1]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h0, h1, h2, Complex.conj_ofReal]
  ring

/-- In the printed expansion with both corrections, `W† = W`, the expectation value of `W` is `4a`
to first order. Source, refuted: arXiv:1607.08115, lines 1572–1581, with `a = z⁴/4`. -/
theorem inner_two_corrections :
    ⟪Ω + (a : ℂ) • W Ω + (a : ℂ) • W Ω, W (Ω + (a : ℂ) • W Ω + (a : ℂ) • W Ω)⟫_ℂ =
      4 * a + 4 * a ^ 2 * ⟪W Ω, W (W Ω)⟫_ℂ := by
  have h := inner_one_correction hW h0 h1 (2 * a)
  rw [show ((2 * a : ℝ) : ℂ) = a + a by push_cast; ring, add_smul, ← add_assoc] at h
  rw [h]
  ring

end Expectation

end PlaquetteExpansion

end LGT
