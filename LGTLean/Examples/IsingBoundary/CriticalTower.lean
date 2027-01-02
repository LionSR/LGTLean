/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.PhysicalCount
import LGTLean.Examples.IsingBoundary.CriticalClosing

/-!
# Unboundedly many low energy states at the transition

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
`periodicMatrix L a b` is the matrix `M = −H`.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

Residual order (`ResidualOrder a b`) is a lower bound on the magnetization per site in a small
longitudinal field `u > 0` that is uniform in `u` and holds on arbitrarily large squares of odd
width. `VanishingAtOnset b` is the statement that the residual magnetization, the limit of the
magnetization per site as first `L → ∞` and then `u ↓ 0`, exists and vanishes at the infimum of the
couplings `a` for which it is positive. It is a result of the literature and is used here as a
hypothesis.

If the criterion fails and there is no residual order, then for every `g > 0` the number of states
of the untwisted sector with energy at most `g` above the lowest one tends to infinity with `L`. The
criterion gives a two-time spin correlation bounded below independently of `L`, and then the number
of states is at least a constant times `L⁴/‖(∑_x Z_x) v‖² − 1`, where `v` is the dual ground state.
Without residual order this ratio tends to infinity. At the transition the criterion fails, and the
absence of residual order follows from `VanishingAtOnset`, which is the only hypothesis not proved
here.

## Main results

* `LGT.Z2.hasSectorTower_of_moment_upper`: a lower bound on the number of states on one torus.
* `LGT.Z2.eventually_hasSectorTower_of_no_residual`: divergence without residual order.
* `LGT.Z2.exists_sharp_untwisted_tower`: divergence at the transition.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary FieldResponse

variable {L : ℕ} [NeZero L] {a b k g β ε : ℝ} {J R : ℕ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `a ≥ 0`, `b = −2β > 0`, and suppose that the finite criterion fails. Let `J, R ≥ 1` be
integers with `4R ≤ L`, `12aJ ≤ R`, `1728abJ² ≤ R` and `e^{−gJ} ≤ η²`, where `η = 1/(2048 R²)`. If
the dual ground state `v` satisfies `(k + 1) ‖(∑_x Z_x) v‖² ≤ η² L⁴`, then the gauge theory has at
least `k` states in the untwisted sector with energies in `(E₀, E₀ + g]`. -/
theorem hasSectorTower_of_moment_upper (ha : 0 ≤ a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hb : b = -(2 * β))
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (hr : 0 < R) (hl : 4 * R ≤ L)
    (h₁ : 12 * a * J ≤ R) (h₂ : 1728 * a * b * J ^ 2 ≤ R)
    (ht : Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2)
    (hk : (k + 1) * (∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2) ≤
      (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 * ((L : ℝ) ^ 2) ^ 2) :
    HasSectorTower L a b 1 k g := by
  obtain ⟨p, q, hpq⟩ := exists_large_groundTwo ha hβ hno hb hi hJ hr hl h₁ h₂
  have hb' : 0 < b := by linarith
  refine hasSectorTower_of_pair ha hb' hi hJ p q ?_
  have h := pow_le_pow_left₀ (by positivity) hpq.le 2
  rw [show 1 / (1024 * (R : ℝ) ^ 2) = 2 * (1 / (2048 * (R : ℝ) ^ 2)) by field_simp; ring] at h
  have h' : (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 ≤
      groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 - Real.exp (-(g * J)) := by
    linarith only [ht, h, sq_nonneg (1 / (2048 * (R : ℝ) ^ 2))]
  rw [← pair_row_spinTotal hb' hi] at hk
  have := NeZero.pos L
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (L : ℝ) ^ 2 by positivity)
  linarith only [hk, mul_le_mul_of_nonneg_right h' (sq_nonneg ((L : ℝ) ^ 2))]

/-- Let `a ≥ 0` and `b > 0`, and suppose that there is no residual order. Then for every `ε > 0` and
all sufficiently large `L`, every normalized ground state `v` of the Ising model satisfies
`‖(∑_x Z_x) v‖² < ε L⁴`. -/
theorem eventually_spin_moment_small (ha : 0 ≤ a) (hb : 0 < b)
    (hn : ¬ ResidualOrder a b) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∀ i, (∀ j, M.eigenvalues j ≤ M.eigenvalues i) →
        (∑ U, (spinTotal U * M.eigenfunction i U) ^ 2) < ε * ((L : ℝ) ^ 2) ^ 2 := by
  by_contra h
  apply hn
  refine residual_of_order ha hb hε ((not_eventually.mp h).mono ?_)
  intro L hL _
  simp only [not_forall, not_lt] at hL
  obtain ⟨_, i, hi, hu⟩ := hL
  exact ⟨i, hi, hu⟩

/-- Let `a ≥ 0` and `b = −2β > 0`, and suppose that the finite criterion fails and that there is no
residual order. Then for all `g > 0` and `k ≥ 0`, on all sufficiently large tori the gauge theory
has at least `k` states in the untwisted sector with energies in `(E₀, E₀ + g]`, counted with
multiplicity. -/
theorem eventually_hasSectorTower_of_no_residual (ha : 0 ≤ a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hb : b = -(2 * β))
    (hn : ¬ ResidualOrder a b) (hg : 0 < g) (hk : 0 ≤ k) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], HasSectorTower L a b 1 k g := by
  obtain ⟨J, R, hJ, hr, h₁, h₂, ht⟩ := exists_block_scale a b hg
  let c := (1 / (2048 * (R : ℝ) ^ 2)) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hk' : 0 < k + 1 := by positivity
  have hs := eventually_spin_moment_small ha (by linarith) hn (div_pos hc hk')
  filter_upwards [eventually_ge_atTop (4 * R), hs] with L hl hL _
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  refine hasSectorTower_of_moment_upper ha hβ hno hb hi hJ hr hl h₁ h₂ ht ?_
  refine (mul_le_mul_of_nonneg_left (hL i hi).le hk'.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hk'.ne']

/-- **Low energy states at the transition.** There is `ℓ > 0` such that for `a > 0` and `β < 0` the
gauge theory has topological order at `(a, 2|β|)` if and only if `a < ℓ |β|`. If `a = ℓ |β|` and the
residual magnetization vanishes at its onset, then for all `g > 0` and `k ≥ 0` the gauge theory has,
on all sufficiently large tori, at least `k` states in the untwisted sector with energies in
`(E₀, E₀ + g]`. No rate of divergence is given. -/
theorem exists_sharp_untwisted_tower :
    ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a = l * |β| → VanishingAtOnset (2 * |β|) →
        ∀ g > 0, ∀ k ≥ 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          HasSectorTower L a (2 * |β|) 1 k g) := by
  obtain ⟨l, hl, h⟩ := sharp_criterion_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun he hon g hg k hk ↦ ?_⟩⟩
  have hb : 2 * |β| = -(2 * β) := by rw [abs_of_neg hβ, mul_neg]
  refine eventually_hasSectorTower_of_no_residual ha.le hβ
    (fun hc ↦ he.not_lt ((h ha hβ).2.mp hc)) hb
    (no_residual_at_onset ha.le hβ (fun c hc hlt ↦ ?_) hb hon) hg hk
  rcases hc.eq_or_lt with he' | hc'
  · subst c
    exact hasFiniteCriterion_of_le le_rfl hβ (by linarith)
  exact (h hc' hβ).2.mpr (hlt.trans_eq he)

end LGT.Z2
