/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CenterSubsets.Counterexample

/-!
# The configurations with a negative weight of the center subset form an open set

Setting: staggered fermions with the gauge group `SU(3)` on a lattice with `N_t` time slices, with
chemical potential `μ` and mass `m` (`dirac`). The weight of the center subset of a configuration
of links is the mean of the determinant of the Dirac operator over the independent multiplication
of all temporal links by elements of the centre of `SU(3)` (`subsetWeight`). arXiv:1508.03522
conjectures that it is positive.

The weight is a continuous function of the links, so the configurations with negative weight form
an open set. By `LGTLean/Models/CenterSubsets/Counterexample.lean` it is not empty on the
`4 × 2 × 2` lattice at `e^μ = 3/2` and mass zero. So the counterexample to the conjecture is not
an isolated configuration.

## Main results

* `LGT.CenterSubsets.continuous_subsetWeight`
* `LGT.CenterSubsets.isOpen_nonempty_subsetWeight_neg`
-/

open Matrix

namespace LGT.CenterSubsets

section Lattice

variable {Nt d : ℕ} [NeZero Nt] {N : Fin d → ℕ} [∀ i, NeZero (N i)]

/-- The staggered Dirac operator depends continuously on the links. -/
theorem continuous_dirac (μ m : ℝ) :
    Continuous fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦ dirac U.1 U.2 μ m := by
  refine continuous_matrix fun x y ↦ ?_
  have h0 (z : Site Nt N) (a b : Fin 3) : Continuous
      fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦
        (U.1 z : Matrix (Fin 3) (Fin 3) ℂ) a b :=
    (continuous_subtype_val.comp ((continuous_apply z).comp continuous_fst)).matrix_elem a b
  have h1 (i : Fin d) (z : Site Nt N) (a b : Fin 3) : Continuous
      fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦
        (U.2 i z : Matrix (Fin 3) (Fin 3) ℂ) a b :=
    (continuous_subtype_val.comp ((continuous_apply z).comp
      ((continuous_apply i).comp continuous_snd))).matrix_elem a b
  simp only [dirac, conjTranspose_apply]
  refine ((Continuous.sub ?_ ?_).add (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (Continuous.sub ?_ ?_))).add continuous_const
  · split_ifs
    · exact continuous_const.mul (h0 _ _ _)
    · exact continuous_const
  · split_ifs
    · exact continuous_const.mul (h0 _ _ _).star
    · exact continuous_const
  · split_ifs
    · exact h1 _ _ _ _
    · exact continuous_const
  · split_ifs
    · exact (h1 _ _ _ _).star
    · exact continuous_const

/-- The weight of a center subset is continuous in the links. -/
theorem continuous_subsetWeight (μ m : ℝ) :
    Continuous fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦
      subsetWeight U.1 U.2 μ m := by
  unfold subsetWeight
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
  have h0 (x : Site Nt N) : Continuous
      fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦ centerElement (k x) * U.1 x := by
    have hx : Continuous fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦ U.1 x :=
      (continuous_apply x).comp continuous_fst
    exact continuous_const.mul hx
  have h : Continuous fun U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) ↦
      ((fun x ↦ centerElement (k x) * U.1 x, U.2) :
        (Site Nt N → SU3) × (Fin d → Site Nt N → SU3)) :=
    (continuous_pi h0).prodMk continuous_snd
  have h1 := (continuous_dirac (Nt := Nt) (N := N) μ m).comp h
  exact h1.matrix_det

/-- If the weight of one configuration is a real number `r < 0`, then the configurations whose
weight has a negative real part form a nonempty open set. -/
theorem isOpen_nonempty_of_neg {μ m r : ℝ} {U₀ : Site Nt N → SU3} {U : Fin d → Site Nt N → SU3}
    (hr : r < 0) (h : subsetWeight U₀ U μ m = r) :
    IsOpen {U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) |
      (subsetWeight U.1 U.2 μ m).re < 0} ∧
    {U : (Site Nt N → SU3) × (Fin d → Site Nt N → SU3) |
      (subsetWeight U.1 U.2 μ m).re < 0}.Nonempty := by
  refine ⟨isOpen_lt (Complex.continuous_re.comp (continuous_subsetWeight _ _)) continuous_const,
    (U₀, U), ?_⟩
  rw [Set.mem_ofPred_eq, h, Complex.ofReal_re]
  exact hr

end Lattice

/-- On the `4 × 2 × 2` lattice at `e^μ = 3/2` and mass zero, the configurations whose weight has a
negative real part form a nonempty open set. -/
theorem isOpen_nonempty_subsetWeight_neg :
    IsOpen {U : (S422 → SU3) × (Fin 2 → S422 → SU3) |
      (subsetWeight U.1 U.2 (Real.log (3 / 2)) 0).re < 0} ∧
    {U : (S422 → SU3) × (Fin 2 → S422 → SU3) |
      (subsetWeight U.1 U.2 (Real.log (3 / 2)) 0).re < 0}.Nonempty := by
  obtain ⟨r, hr, h⟩ := exists_subsetWeight_neg
  exact isOpen_nonempty_of_neg hr h

end LGT.CenterSubsets
