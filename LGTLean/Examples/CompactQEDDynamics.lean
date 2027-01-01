/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDFluxTail
import LGTLean.Gauge.Divergence
import LGTLean.Net.BasisL2
import LGTLean.Reduction.FluxSpread

/-!
# The dynamics of compact QED without a truncation of the fluxes

The Kogut–Susskind Hamiltonian of compact QED on an arbitrary finite lattice,
`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)`, is unbounded on the square-summable functions of
the fluxes `l : E → ℤ`. This file applies `LGTLean/Reduction/Propagator.lean` to it: the dynamics
`U(t) = e^{-i t H}` (`LGT.FluxTail.HopData.propagator` for `LGT.CompactQED.hopData`) exists for all
times on the whole Hilbert space, and `U(t) ψ` is the only solution of the Schrödinger equation
for every initial state `ψ` with `Σ_l (Σ_e l_e²)² |ψ(l)|² < ∞`, that is, with a square-summable
`H_E ψ`, `H_E` the electric energy (`LGT.CompactQED.existsUnique_solution`). On the states of finite
support, where the library defines `H` with no analysis (`LGT.ZNLimit.hamiltonianKS`), the
derivative of `U(t) y` is `-i U(t) H y` (`LGT.CompactQED.hasDerivAt_propagator_toL2`).

* The dynamics preserves the Gauss law: it commutes with the projection onto the fluxes of any given
  divergence (`LGT.CompactQED.propagator_cut_divergence`).
* The flux of a link in at most `n` plaquettes spreads at a finite rate: from `|l_e| < a` it reaches
  `|l_e| ≥ a + D` in the time `t` with amplitude at most `√2 exp(sinh(1) n |t| / g² - D)`, for every
  initial state, whatever its energy (`LGT.CompactQED.norm_cut_propagator_le`).

Source of the Hamiltonian: arXiv:1503.02312, `eq:abKS` (line 726). For the dynamics of
Kogut–Susskind Hamiltonians, on infinite lattices as well, see arXiv:1512.06319.

## Main results

* `LGT.CompactQED.existsUnique_solution` — **existence and uniqueness of the dynamics**.
* `LGT.CompactQED.hasDerivAt_propagator_toL2` — the generator is the Hamiltonian of the library.
* `LGT.CompactQED.propagator_cut_divergence` — conservation of the Gauss law.
* `LGT.CompactQED.norm_cut_propagator_le` — the spreading of the flux of a link.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail ZNLimit

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

/-- A state with `|l_e| < a` on every link lies in the domain of the Hamiltonian. This and
`LGT.FluxTail.HopData.hasDerivAt_propagator` give the solution that the theorems on local
observables and on the truncation of the fluxes start from. -/
theorem exists_act_of_support {a : ℕ} {ψ : ℓ²(E → ℤ, ℂ)}
    (h0 : ∀ e l, (a : ℤ) ≤ |l e| → ψ l = 0) :
    ∃ h : ℓ²(E → ℤ, ℂ), ∀ l, h l = (hopData Λ plaq g).act ψ l := by
  refine HopData.exists_act_of_bounded (C := g ^ 2 / 2 * ∑ _e : E, (a : ℝ) ^ 2) fun l hl ↦ ?_
  change |g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2| ≤ _
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
  have h1 : |l e| ≤ (a : ℤ) := (not_le.1 fun h ↦ hl (h0 e l h)).le
  have h2 : |(l e : ℝ)| ≤ a := by exact_mod_cast h1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

variable (Λ plaq g) in
/-- **Existence and uniqueness of the dynamics of compact QED**, with no truncation of the fluxes.
For every `ψ ∈ ℓ²` with `Σ_l (Σ_e l_e²)² |ψ(l)|² < ∞` there is exactly one `u : ℝ → ℓ²` with
`u(0) = ψ` and `u'(t) = -i H u(t)` for all `t`, `H` the Kogut–Susskind Hamiltonian; it is `U(t) ψ`,
by `LGT.FluxTail.HopData.eq_propagator`. -/
theorem existsUnique_solution {ψ : ℓ²(E → ℤ, ℂ)}
    (hψ : Summable fun l : E → ℤ ↦ ((∑ e, (l e : ℝ) ^ 2) * ‖ψ l‖) ^ 2) :
    ∃! u : ℝ → ℓ²(E → ℤ, ℂ), u 0 = ψ ∧ ∃ h : ℝ → ℓ²(E → ℤ, ℂ),
      (∀ t, HasDerivAt u (-Complex.I • h t) t) ∧ ∀ t l, h t l = (hopData Λ plaq g).act (u t) l :=
  (hopData Λ plaq g).existsUnique_solution <| (hψ.mul_left ((g ^ 2 / 2) ^ 2)).congr fun l ↦ by
    change _ = (g ^ 2 / 2 * (∑ e, (l e : ℝ) ^ 2) * ‖ψ l‖) ^ 2
    ring

variable (Λ plaq g) in
/-- **The generator is the Hamiltonian of the library**: for a state `y` of finite support,
`d/dt U(t) y = -i U(t) H y`, `H` the Kogut–Susskind Hamiltonian as an operator on the finite
combinations of the flux states. -/
theorem hasDerivAt_propagator_toL2 [Fintype V] [DecidableEq V] (y : (E → ℤ) →₀ ℂ) (t : ℝ) :
    HasDerivAt (fun t ↦ (hopData Λ plaq g).propagator t (toL2 Finsupp.basisSingleOne y))
      (-Complex.I • (hopData Λ plaq g).propagator t
        (toL2 Finsupp.basisSingleOne (hamiltonianKS Λ plaq g y))) t :=
  HopData.hasDerivAt_propagator (fun l ↦ hamiltonianKS_apply Λ plaq g y l) t

/-- **The dynamics preserves the Gauss law.** It commutes with the projection onto the fluxes with
the divergence `q v` at every vertex `v`, for any charges `q`. -/
theorem propagator_cut_divergence [DecidableEq V] (q : V → ℤ) (t : ℝ) (ψ : ℓ²(E → ℤ, ℂ)) :
    cut {l | ∀ v, Λ.divergence l v = q v} ((hopData Λ plaq g).propagator t ψ) =
      (hopData Λ plaq g).propagator t (cut {l | ∀ v, Λ.divergence l v = q v} ψ) :=
  HopData.propagator_cut (fun p l ↦ forall_congr' fun v ↦ by
    change Λ.divergence (l + (plaq p).2.flow) v = q v ↔ _
    rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]) t ψ

/-- **The flux of a link spreads at a finite rate.** Let the link `e` lie in at most `n` plaquettes,
each passing it at most once. For every state `ψ` supported on `|l_e| < a`, whatever its energy and
its fluxes on the other links, the part of `U(t) ψ` with `|l_e| ≥ a + D` has norm at most
`√2 exp(sinh(1) n |t| / g² - D) ‖ψ‖`. -/
theorem norm_cut_propagator_le {e : E} (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {a : ℤ}
    {ψ : ℓ²(E → ℤ, ℂ)} (h0 : ∀ l, a ≤ |l e| → ψ l = 0) (D : ℕ) (t : ℝ) :
    ‖cut {l | a + D ≤ |l e|} ((hopData Λ plaq g).propagator t ψ)‖ ≤
      √2 * Real.exp (Real.sinh 1 * n * |t| / g ^ 2 - D) * ‖ψ‖ := by
  refine ((isFluxCoordinate (g := g) e hflow hn).norm_cut_propagator_le h0 D t).trans (le_of_eq ?_)
  congr 4
  ring

end CompactQED

end LGT
