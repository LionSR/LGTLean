/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriticalFace
import LGTLean.Examples.IsingBoundary.OddGap
import LGTLean.Examples.Z2Square.CriticalPoint

/-!
# Inverse polynomial gaps in both parity sectors at and above the transition

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`. `HasGapAboveOdd L a b d` means that the
functions that are odd under the flip of all spins have a lowest state `q` of `H` and that
`⟨f, M f⟩ ≤ (s − d) ‖f‖²` for all odd `f` orthogonal to `q`, where `s` is the eigenvalue of `M` at
`q`.

This model is dual to the ℤ₂ lattice gauge theory with electric coupling `a` and magnetic coupling
`b`. `HasTopologicalOrder a b` says that this theory has on the `L × L` torus four lowest levels,
one in each winding sector, with exponentially small splittings and a gap above them that is uniform
in `L`. For `a > 0` and `b = 2|β| > 0` it holds if and only if `a < ℓ |β|`, for a number `ℓ > 0`.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

For `a ≥ ℓ |β|`, `b = 2|β|`, there is `c > 0` such that on every periodic square both the even gap
and the gap above the lowest odd state are at least `c/L³⁸`. This includes the transition
`a = ℓ |β|`, and `L` may be odd. The bounds are inside each sector; nothing is asserted about the
distance of the lowest energies of the two sectors. The constant is explicit if the criterion fails
at every coupling larger than `a`.

The exponent is `38 = 2 · 16 + 6`: the amplitudes of the ground state at axial pairs are at least of
order `L⁻¹⁶`, they enter with the square, and the Poincaré inequality on the torus contributes
`L⁻⁶`.

## Main results

* `LGT.Ising.Boundary.both_gaps_of_boundary`: the gaps from a lower bound on amplitudes.
* `LGT.Ising.Boundary.both_gaps_of_failure_above`: the explicit bound.
* `LGT.Ising.Boundary.gaps_without_topological_order`,
  `LGT.Ising.Boundary.exists_sharp_internal_gaps`: the bounds outside the topologically ordered
  phase.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (HasFiniteCriterion pairCharge)

variable {a β : ℝ}

/-- Let `a, b > 0` and `0 ≤ c ≤ 1`. If the normalized amplitude of the ground state at the pair
`{0, 2r e₁}` is at least `c/L¹⁶` for all `r ≥ 1` with `4r + 1 ≤ L`, then the even gap and the gap
above the lowest odd state are both at least `a (a/(a + 4b)) (c (a/(a + 4b))²)² / (24 L³⁸)`. -/
theorem both_gaps_of_boundary {L : ℕ} [NeZero L] {b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)}
    (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues i)
    (h : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
      c / (L : ℝ) ^ 16 ≤ boundaryAmplitude
        ((isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenfunction i)
        (pairCharge 0 (Pi.single 0 (2 * r)))) :
    let d := a * (a / (a + 4 * b)) * (c * (a / (a + 4 * b)) ^ 2) ^ 2 / 24 / (L : ℝ) ^ 38
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  intro d
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  let k := c / (L : ℝ) ^ 16
  have hk : k ≤ 1 := (div_le_self hc (one_le_pow₀ hL)).trans hc'
  have hp := axis_of_constant_face ha hb hk hi fun r hr hr' ↦ by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h r hr hr'
  have he : d = a * (a / (a + 4 * b)) * (k * (a / (a + 4 * b)) ^ 2) ^ 2 / (24 * (L : ℝ) ^ 6) := by
    unfold d k
    field_simp
  rw [he]
  have hk₀ : 0 ≤ k := by unfold k; positivity
  exact ⟨hasEvenGap_of_axis ha hb (by positivity) hi hp,
    hasGapAboveOdd_of_axis ha hb (by positivity) hi hp⟩

/-- Let `a > 0`, `b = −2β > 0`, and suppose that the finite criterion fails at every coupling larger
than `a`. Then on every square the even gap and the gap above the lowest odd state are at least
`a (a/(a + 4b)) (c (a/(a + 4b))²)² / (24 L³⁸)` with `c = 1/(65536 (8 (1025 + a))²)`. -/
theorem both_gaps_of_failure_above (ha : 0 < a) (hβ : β < 0)
    (hno : ∀ y, a < y → ¬ HasFiniteCriterion y β) (L : ℕ) [NeZero L] :
    let b := -(2 * β)
    let c := 1 / (65536 * (8 * (1024 + (a + 1))) ^ 2)
    let d := a * (a / (a + 4 * b)) * (c * (a / (a + 4 * b)) ^ 2) ^ 2 / 24 / (L : ℝ) ^ 38
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  intro b c d
  have hb : 0 < b := by unfold b; linarith
  have hc : c ≤ 1 := by
    have hu : 1 ≤ (8 * (1024 + (a + 1))) ^ 2 := one_le_pow₀ (by linarith)
    unfold c
    rw [div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) hu
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  apply both_gaps_of_boundary ha hb (by unfold c; positivity) hc hi
  intro r hr hr'
  unfold c
  rw [div_div]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using critical_face ha hβ (lt_add_one a) hno hi hr hr'

/-- If the gauge theory with `a > 0` and `b = 2|β|`, `β < 0`, has no topological order, then there
is `c > 0` such that for every `L ≥ 1` the even gap and the gap above the lowest odd state are at
least `c/L³⁸`. -/
theorem gaps_without_topological_order (ha : 0 < a) (hβ : β < 0)
    (h : ¬ Z2.HasTopologicalOrder a (2 * |β|)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      HasEvenGap L a (2 * |β|) (c / (L : ℝ) ^ 38) ∧
      HasGapAboveOdd L a (2 * |β|) (c / (L : ℝ) ^ 38) := by
  obtain ⟨l, _, hl⟩ := Z2.exists_topologicalOrder_iff
  have he : l * |β| ≤ a := le_of_not_gt fun h' ↦ h ((hl ha hβ).1.mpr h')
  have hno (y : ℝ) (hy : a < y) : ¬ HasFiniteCriterion y β := fun hc ↦
    (hc.hasBoundedEnergy (ha.trans hy).le hβ).not_hasLinearEnergyLimit
      (((hl (ha.trans hy) hβ).2.2 (he.trans_lt hy)).2)
  rw [abs_of_neg hβ, mul_neg]
  refine ⟨_, ?_, fun L _ ↦ both_gaps_of_failure_above ha hβ hno L⟩
  have hb : 0 < -(2 * β) := by linarith
  positivity

/-- **Gaps inside both parity sectors.** There is `ℓ > 0` such that for `a > 0` and `β < 0` the
gauge theory has topological order at `(a, 2|β|)` if and only if `a < ℓ |β|`, and such that for
`a ≥ ℓ |β|` the even gap and the gap above the lowest odd state are at least `c/L³⁸` for every
`L ≥ 1`, with a constant `c > 0` that depends on `a` and `β`. -/
theorem exists_sharp_internal_gaps : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (Z2.HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (l * |β| ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      HasEvenGap L a (2 * |β|) (c / (L : ℝ) ^ 38) ∧
      HasGapAboveOdd L a (2 * |β|) (c / (L : ℝ) ^ 38)) := by
  obtain ⟨l, h, hl⟩ := Z2.exists_topologicalOrder_iff
  exact ⟨l, h, fun ha hβ ↦ ⟨(hl ha hβ).1, fun h' ↦ gaps_without_topological_order ha hβ
    fun hu ↦ h'.not_gt ((hl ha hβ).1.mp hu)⟩⟩

end LGT.Ising.Boundary
