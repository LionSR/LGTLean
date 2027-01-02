/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Residual
import LGTLean.Examples.IsingBoundary.BlockClosing
import LGTLean.Examples.Z2Square.CriticalPoint
import LGTLean.Examples.IsingGaugeWeakElectric

/-!
# The even gap closes at the critical point if the magnetization vanishes there

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`.

This model is dual to the ℤ₂ lattice gauge theory with electric coupling `a` and magnetic coupling
`b`. `HasTopologicalOrder a b` says that this theory on the `L × L` torus has four lowest levels,
one in each winding sector, with exponentially small splittings and a gap above them that is uniform
in `L`.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations. The criterion holds exactly
in the topologically ordered phase `a < ℓ |β|`, for a number `ℓ > 0`, and it fails at the transition
`a = ℓ |β|`.

Residual order (`ResidualOrder a b`) is a lower bound on the magnetization per site in a small
longitudinal field `u > 0` that is uniform in `u` and holds on arbitrarily large squares. If the
criterion fails and the even gap stays above some `g > 0` on infinitely many squares, then there is
residual order. Below the transition there is none. So if the residual magnetization vanishes at its
onset (`VanishingAtOnset b`), a result of the literature that is a hypothesis here, then there is no
residual order at the transition, and the even gap tends to zero there. That the onset of the
magnetization and the transition coincide is not assumed.

## Main results

* `LGT.Ising.Boundary.residual_of_frequent_gap`: a persistent even gap implies residual order.
* `LGT.Ising.Boundary.even_closing`: the even gap closes, under the hypothesis on the magnetization.
* `LGT.Ising.Boundary.sharp_criterion_iff`: the criterion and topological order have the same
  threshold.
* `LGT.Ising.Boundary.exists_sharp_even_closing`: closing of the even gap at the transition.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {a b β g : ℝ}

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that the finite criterion fails. If for some `g > 0` the
even gap is at least `g` on infinitely many squares, then there is residual order. -/
theorem residual_of_frequent_gap (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) (hg : 0 < g)
    (hf : ∃ᶠ L : ℕ in atTop, ∀ [NeZero L], HasEvenGap L a b g) : ResidualOrder a b := by
  obtain ⟨ε, hε, he⟩ := uniform_order_of_even_gap ha hβ hno hb hg
  refine residual_of_order ha (by linarith) hε ((hf.and_eventually he).mono ?_)
  rintro L ⟨hgap, hu⟩ _
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  exact ⟨i, hi, spin_lower (a := a) (b := b) (i := i) fun p q ↦ (hu hgap i hi p q).le⟩

/-- Suppose that the finite criterion holds at every `c` with `0 ≤ c < a`, and that the residual
magnetization for the transverse field `b = −2β > 0` vanishes at its onset. Then there is no
residual order at `a`. -/
theorem no_residual_at_onset (ha : 0 ≤ a) (hβ : β < 0)
    (hbelow : ∀ c, 0 ≤ c → c < a → HasFiniteCriterion c β)
    (hb : b = -(2 * β)) (hon : VanishingAtOnset b) : ¬ ResidualOrder a b := by
  intro ho
  obtain ⟨c, hc, hca, hc'⟩ := hon.smaller (by linarith) ha ho
  exact no_residual_of_criterion hc hβ (hbelow c hc hca) hb hc'

/-- Suppose that the finite criterion fails at `a ≥ 0` and holds at every smaller coupling, and that
the residual magnetization for `b = −2β > 0` vanishes at its onset. Then for every `g > 0` the even
gap is less than `g` on all sufficiently large squares. -/
theorem even_closing (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hbelow : ∀ c, 0 ≤ c → c < a → HasFiniteCriterion c β)
    (hb : b = -(2 * β)) (hon : VanishingAtOnset b) (hg : 0 < g) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ¬ HasEvenGap L a b g := by
  have hn := no_residual_at_onset ha hβ hbelow hb hon
  have hf : ¬ ∃ᶠ L : ℕ in atTop, ∀ [NeZero L], HasEvenGap L a b g := fun h ↦
    hn (residual_of_frequent_gap ha hβ hno hb hg h)
  filter_upwards [not_frequently.mp hf] with L hl _ h
  apply hl
  intro _
  exact h

/-- There is `ℓ > 0` such that for `a > 0` and `β < 0` topological order at `(a, 2|β|)` and the
finite criterion at `(a, β)` are both equivalent to `a < ℓ |β|`. In particular the criterion fails
at `a = ℓ |β|`. No hypothesis on the magnetization is made. -/
theorem sharp_criterion_iff : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (HasFiniteCriterion a β ↔ a < l * |β|) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, ⟨fun hc ↦ ?_, fun hlt ↦ ?_⟩⟩⟩
  · apply (h ha hβ).1.mp
    rw [abs_of_neg hβ, mul_neg]
    exact hasTopologicalOrder_of_criterion ha.le hβ hc
  exact hasFiniteCriterion_of_lt (l := l)
    (fun hx hy hz ↦ ((h hx hy).2.1 hz).2) ha hβ hlt

/-- **Closing of the even gap.** There is `ℓ > 0` such that for `a > 0` and `β < 0` the gauge theory
has topological order at `(a, 2|β|)` if and only if `a < ℓ |β|`, and such that at `a = ℓ |β|`, if
the residual magnetization vanishes at its onset, the even gap of the dual Ising model tends to zero
as `L → ∞` through all integers. -/
theorem exists_sharp_even_closing : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a = l * |β| → VanishingAtOnset (2 * |β|) → ∀ g > 0,
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ¬ HasEvenGap L a (2 * |β|) g) := by
  obtain ⟨l, hl, h⟩ := sharp_criterion_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun he hon g hg ↦ ?_⟩⟩
  refine even_closing ha.le hβ (fun hc ↦ he.not_lt ((h ha hβ).2.mp hc))
    (fun c hc hlt ↦ ?_) (by rw [abs_of_neg hβ, mul_neg]) hon hg
  rcases hc.eq_or_lt with he' | hc'
  · subst c
    exact hasFiniteCriterion_of_le le_rfl hβ (by linarith)
  exact (h hc' hβ).2.mpr (hlt.trans_eq he)

end LGT.Ising.Boundary
