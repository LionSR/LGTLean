/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDFluxTail
import LGTLean.Gauge.Lattices.RectangleEnergy
import QICLean.Probability.HeightGap

/-!
# The gap of compact QED from the height correlation

On the open rectangle with `m` by `n` plaquettes and no static charges,
the plaquette heights label the orthonormal basis of all closed integer
fluxes. The diagonal part of the Kogut–Susskind Hamiltonian has finite
sublevel sets in this basis. It is even and submodular. Each hopping term
raises or lowers one height with coefficient `-1/(2g²)`. We retain the
physical energy units of `LGT.CompactQED.hopData` throughout.

Source: [the compact QED problem, Section 2](../../docs/conjectures/compact_qed_gap.md),
Theorem 2. A square with `L` vertices on each side has `m = n = L - 1`.
The spectrum here is in the real Hilbert space of functions of the
fluxes. No cutoff on the heights or time discretization is used.
-/

open Filter Topology ProbabilityTheory
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.CompactQED

open Rectangle

/-- All closed integer fluxes, with no restriction on the electric energy. -/
abbrev RectangleFlux (m n : ℕ) :=
  {l : RectangleLink m n → ℤ // (squareRectangle m n).IsDivergenceFree l}

/-- The configuration basis of the sector without charges, indexed by
the unique plaquette heights with exterior value zero. -/
def rectangleBasis (m n : ℕ) :
    HilbertBasis (Fin m × Fin n → ℤ) ℝ ℓ²(RectangleFlux m n, ℝ) :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ²(RectangleFlux m n, ℝ))).reindex
    (heightEquiv ℤ m n).symm

variable {m n : ℕ} {g : ℝ}

/-- The amplitude in this basis is the value at the corresponding flux. -/
theorem rectangleBasis_repr (u : ℓ²(RectangleFlux m n, ℝ)) (x : Fin m × Fin n → ℤ) :
    (rectangleBasis m n).repr u x = u (heightEquiv ℤ m n x) := by
  rw [rectangleBasis, HilbertBasis.repr_reindex_apply]
  rfl

/-- Spectral data for the Hamiltonian on the open rectangle. The
diagonal is pulled back from the electric term of `hopData`. -/
abbrev RectangleSystem (m n : ℕ) (g : ℝ) :=
  HeightSystem (rectangleBasis m n) (fun _ ↦ (g ^ 2)⁻¹ / 2)
    (fun x ↦ (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).diag
      (heightFlux x))

/-- The diagonalization, positive vacuum, semigroup and all the height
vectors exist without truncation.
Source: [compact QED, Theorem 2](../../docs/conjectures/compact_qed_gap.md),
the height representation in Section 0 and the lattice inequality in Section 2. -/
theorem rectangleSystem_nonempty (m n : ℕ) (hg : g ≠ 0) :
    Nonempty (RectangleSystem m n g) := by
  refine HeightSystem.nonempty _ (fun _ ↦ by positivity) (fun x ↦ ?_)
    (fun x ↦ ?_) (fun x y ↦ ?_) (fun a ↦ ?_)
  · simp only [hopData]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · simp only [hopData, heightFlux_neg, Pi.neg_apply, Int.cast_neg, neg_sq]
  · simp only [hopData, ← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun e _ ↦ by
      simpa only [add_zero] using heightFlux_sq_submodular x y e 0
  · have H := tendsto_diag_cofinite (Λ := squareRectangle m n)
      (plaq := squareRectanglePlaquettes m n) hg
    have H' := eventually_cofinite.mp (H.eventually (eventually_gt_atTop a))
    exact (H'.preimage heightFlux_injective.injOn).subset fun x hx ↦ not_lt.mpr hx

/-- **The height detects the first excited energy.** On an open
rectangle with at least one plaquette the coefficient of the leading
exponential in the total height correlation is positive. Each of the
individual two-time correlations is nonnegative.

Source: [compact QED, Theorem 2](../../docs/conjectures/compact_qed_gap.md).
The spectrum and vectors in the statement exist by `rectangleSystem_nonempty`. -/
theorem RectangleSystem.height_gap [NeZero m] [NeZero n] (A : RectangleSystem m n g) :
    (∀ i j t, 0 ≤ t → 0 ≤ ⟪A.u i, A.S t (A.u j)⟫_ℝ) ∧
    ∃ k, k ≠ A.o ∧ 0 < A.e k - A.e A.o ∧
      (∀ j, j ≠ A.o → A.e k - A.e A.o ≤ A.e j - A.e A.o) ∧
      A.v.repr (∑ i, A.u i) k ≠ 0 ∧
      Tendsto (fun t ↦ -Real.log (heightCorrelationSum A.S A.u t) / t) atTop
        (𝓝 (A.e k - A.e A.o)) ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun t ↦ Real.exp ((A.e k - A.e A.o) * t) * heightCorrelationSum A.S A.u t)
          atTop (𝓝 c) ∧
        ∀ t, 0 ≤ t → c * Real.exp (-(A.e k - A.e A.o) * t) ≤ heightCorrelationSum A.S A.u t ∧
          heightCorrelationSum A.S A.u t ≤ ‖∑ i, A.u i‖ ^ 2 * Real.exp (-(A.e k - A.e A.o) * t) :=
  ⟨A.nonneg, A.spec.gap A.heights⟩

/-- **Uniform gap criterion.** The rate is common to all squares.
The prefactor may grow arbitrarily with the side length. Indexing the
squares by `L` here gives `L + 1` plaquettes and `L + 2` vertices per side.

Source: [compact QED, Theorem 2](../../docs/conjectures/compact_qed_gap.md),
last assertion. No volume-independent positive rate is asserted. -/
theorem uniform_gap_iff_height_decay (A : ∀ L : ℕ, RectangleSystem (L + 1) (L + 1) g) (d : ℝ) :
    (∀ L, ∀ j, j ≠ (A L).o → d ≤ (A L).e j - (A L).e (A L).o) ↔
      ∀ L, ∃ C : ℝ, ∀ t, 0 ≤ t →
        heightCorrelationSum (A L).S (A L).u t ≤ C * Real.exp (-d * t) :=
  forall_congr' fun L ↦ (A L).spec.rate_iff (A L).heights d

end LGT.CompactQED
