/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.GaugedCompact

/-!
# Expectation values with the virtual modes projected out

For a Gaussian fermionic projected entangled pair state the virtual modes are left in the state of
the bonds, which does not depend on the gauge field. So the probability density of the gauge field
is the same for the gauged state and for the state with the virtual modes projected onto their
vacuum, and so are the expectation values of functions of the gauge field, in particular of Wilson
loops. No unitarity of the representations is assumed.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, `globPEPS` (lines
173–179), for the projected state; Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 190–206, for
the probability density.

## Main results

* `LGT.FermionicPEPS.density_gaussian_projectedState`,
  `LGT.FermionicPEPS.expect_wilsonLoop_projectedState`.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock
open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {T : ∀ x, Matrix (VertexMode n r s Λ x) (VertexMode n r s Λ x) ℂ}
  {B : ∀ e, Matrix (r e ⊕ s e) (r e ⊕ s e) ℂ}
  {hT : ∀ x g, vertexRep Λ Dm Dout Din x g * (T x - (T x)ᵀ) *
    (vertexRep Λ Dm Dout Din x g)ᵀ = T x - (T x)ᵀ}
  {hB : ∀ e g, (linkRep Dout Din e g)ᴴ * (B e - (B e)ᵀ) * (linkRep Dout Din e g).map star =
    B e - (B e)ᵀ}

/-- The norm of the state in a background field is that of the projected state times the norm of the
state of the bonds. -/
theorem norm_sq_gaussian_backgroundState (g : E → G) :
    ‖(gaussian T B hT hB).backgroundState g‖ ^ 2 =
      ‖bondState B‖ ^ 2 * ‖(gaussian T B hT hB).projectedState g‖ ^ 2 := by
  have h : ((‖(gaussian T B hT hB).backgroundState g‖ ^ 2 : ℝ) : ℂ) =
      ((‖bondState B‖ ^ 2 * ‖(gaussian T B hT hB).projectedState g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, coe_norm_sq_eq_fockInner, coe_norm_sq_eq_fockInner,
      coe_norm_sq_eq_fockInner, gaussian_projectedState, gaussian_backgroundState,
      fockInner_prodVec, fockInner_prodVec, fockInner_one_one, mul_one, mul_comm]
  exact_mod_cast h

variable [MeasurableSpace G] (μ : Measure G)

/-- **The probability density of the gauge field is the same after projecting the virtual modes onto
their vacuum.** -/
theorem density_gaussian_projectedState (g : E → G) :
    density (Measure.pi fun _ : E ↦ μ) (gaussian T B hT hB).projectedState g =
      density (Measure.pi fun _ : E ↦ μ) (gaussian T B hT hB).backgroundState g := by
  have h0 : ‖bondState B‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr isGaussian_bondState.ne_zero)
  simp only [density, norm_sq_gaussian_backgroundState, integral_const_mul]
  exact (mul_div_mul_left _ _ h0).symm

/-- **The expectation values of Wilson loops are the same after projecting the virtual modes onto
their vacuum.** -/
theorem expect_wilsonLoop_projectedState [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [BorelSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {m : Type*} [Fintype m] [DecidableEq m] {D : G →* Matrix m m ℂ} (hD : Continuous D)
    (hDout : ∀ e, Continuous (Dout e)) {x : V} (p : Λ.Path x x) :
    expect ((compactSystem r s Λ Dm μ hD).wilsonLoop p)
        (((gaussian T B hT hB).memLp_projectedState μ hDout 2).toLp _) =
      expect ((compactSystem r s Λ Dm μ hD).wilsonLoop p)
        ((gaussian T B hT hB).gaugedStateL2 μ hDout) := by
  rw [expect_wilsonLoop, CompactGroup.expect_wilsonLoop μ hD Λ _ _ _ p]
  simp only [density_gaussian_projectedState]

end FermionicPEPS

end LGT

end
