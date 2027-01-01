/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Models.FluxMatter.FluxTail
import LGTLean.Net.BasisL2
import LGTLean.Reduction.FluxSpread

/-!
# The dynamics of `U(1)` gauge theory with fermions, without a truncation of the fluxes

The Kogut–Susskind Hamiltonian with fermionic matter on an arbitrary finite lattice,

`H = (g²/2) Σ_e l_e² + Σ_v m_v n_v - (1/(2g²)) Σ_p (U_p + U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

is unbounded on the square-summable functions of the occupations and of the integer fluxes. This
file applies `LGTLean/Reduction/Propagator.lean` to it: the dynamics `U(t) = e^{-i t H}`
(`LGT.FluxTail.HopData.propagator` for `LGT.FluxMatter.hopData`) exists for all times on the whole
Hilbert space, and `U(t) ψ` is the only solution of the Schrödinger equation for every initial state
`ψ` with a square-summable `H_E ψ`, `H_E = (g²/2) Σ_e l_e²`
(`LGT.FluxMatter.existsUnique_solution`). On the states of finite support, where the library defines
`H` with no analysis (`LGT.FluxMatter.hamiltonianU1`), the derivative of `U(t) y` is `-i U(t) H y`
(`LGT.FluxMatter.hasDerivAt_propagator_toL2`).

* The dynamics preserves the Gauss law: it commutes with the projection onto the configurations
  with `div_v l - n_v = q_v` at every vertex (`LGT.FluxMatter.propagator_cut_gaussLaw`).
* The flux of a link in at most `n` plaquettes, with hopping amplitude at most `κ`, spreads at a
  finite rate: from `|l_e| < a` it reaches `|l_e| ≥ a + D` in the time `t` with amplitude at most
  `√2 exp(sinh(1) (n / g² + 2κ) |t| - D)`, for every initial state, whatever its energy
  (`LGT.FluxMatter.norm_cut_propagator_le`).

Source of the Hamiltonian: arXiv:1503.02312, lines 450–530 and 1960–2010. For the dynamics of
Kogut–Susskind Hamiltonians with fermions, on infinite lattices as well, see arXiv:1512.06319.

## Main results

* `LGT.FluxMatter.existsUnique_solution` — **existence and uniqueness of the dynamics**.
* `LGT.FluxMatter.hasDerivAt_propagator_toL2` — the generator is the Hamiltonian of the library.
* `LGT.FluxMatter.propagator_cut_gaussLaw` — conservation of the Gauss law.
* `LGT.FluxMatter.norm_cut_propagator_le` — the spreading of the flux of a link.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail AbelianFlux

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ}
  {t : E → ℂ}

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] [Fintype E] in
/-- The mass term is bounded. -/
theorem abs_massTerm_le (c : (V → Bool) × (E → ℤ)) :
    |∑ v, m v * if c.1 v then 1 else 0| ≤ ∑ v, |m v| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  split_ifs <;> simp

/-- A state with `|l_e| < a` on every link lies in the domain of the Hamiltonian. This and
`LGT.FluxTail.HopData.hasDerivAt_propagator` give the solution that the theorems on local
observables and on the truncation of the fluxes start from. -/
theorem exists_act_of_support {a : ℕ} {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (h0 : ∀ e c, (a : ℤ) ≤ |c.2 e| → ψ c = 0) :
    ∃ h : ℓ²((V → Bool) × (E → ℤ), ℂ), ∀ c, h c = (hopData Λ plaq g m t).act ψ c := by
  refine HopData.exists_act_of_bounded
    (C := g ^ 2 / 2 * ∑ _e : E, (a : ℝ) ^ 2 + ∑ v, |m v|) fun c hc ↦ ?_
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_massTerm_le c))
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
  have h1 : |c.2 e| ≤ (a : ℤ) := (not_le.1 fun h ↦ hc (h0 e c h)).le
  have h2 : |(c.2 e : ℝ)| ≤ a := by exact_mod_cast h1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

variable (Λ plaq g m t) in
/-- **Existence and uniqueness of the dynamics of `U(1)` gauge theory with fermions**, with no
truncation of the fluxes. For every `ψ ∈ ℓ²` with `Σ_{n,l} (Σ_e l_e²)² |ψ(n, l)|² < ∞` there is
exactly one `u : ℝ → ℓ²` with `u(0) = ψ` and `u'(s) = -i H u(s)` for all `s`, `H` the
Kogut–Susskind Hamiltonian; it is `U(s) ψ`, by `LGT.FluxTail.HopData.eq_propagator`. -/
theorem existsUnique_solution {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hψ : Summable fun c : (V → Bool) × (E → ℤ) ↦ ((∑ e, (c.2 e : ℝ) ^ 2) * ‖ψ c‖) ^ 2) :
    ∃! u : ℝ → ℓ²((V → Bool) × (E → ℤ), ℂ), u 0 = ψ ∧ ∃ h : ℝ → ℓ²((V → Bool) × (E → ℤ), ℂ),
      (∀ s, HasDerivAt u (-Complex.I • h s) s) ∧
        ∀ s c, h s c = (hopData Λ plaq g m t).act (u s) c := by
  obtain ⟨φ, hφ⟩ := UniformTrotter.IsMul.exists_iff.2 hψ
  refine (hopData Λ plaq g m t).existsUnique_solution (UniformTrotter.IsMul.exists_iff.1
    (hφ.exists_of_le (C := ∑ v, |m v|) (C' := g ^ 2 / 2) fun c ↦ ?_))
  refine (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add (abs_massTerm_le c) ?_))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / 2)]

section Library

variable {G : Type*} [Group G] (c : G →* ℂˣ) (s : V → ℤ)

variable (plaq g m t) in
/-- **The generator is the Hamiltonian of the library**: for a state `y` of finite support, on a
lattice without self-loops, `d/dr U(r) y = -i U(r) H y`, `H` the Kogut–Susskind Hamiltonian as an
operator on the finite combinations of the states of definite occupations and fluxes. -/
theorem hasDerivAt_propagator_toL2 (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (y : StateSpace ℂ ℤ V E) (r : ℝ) :
    HasDerivAt (fun r ↦ (hopData Λ plaq g m t).propagator r
        (toL2 (tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)) y))
      (-Complex.I • (hopData Λ plaq g m t).propagator r
        (toL2 (tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ))
          (hamiltonianU1 Λ plaq g m t c s y))) r :=
  HopData.hasDerivAt_propagator (fun x ↦ repr_hamiltonianU1 Λ plaq g m t c s hΛ y x) r

end Library

/-- **The dynamics preserves the Gauss law.** It commutes with the projection onto the
configurations with `div_v l - n_v = q_v` at every vertex, for any charges `q`. -/
theorem propagator_cut_gaussLaw (q : V → ℤ) (r : ℝ) (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) :
    cut {c | ∀ v, Λ.divergence c.2 v - occNum c.1 v = q v}
        ((hopData Λ plaq g m t).propagator r ψ) =
      (hopData Λ plaq g m t).propagator r
        (cut {c | ∀ v, Λ.divergence c.2 v - occNum c.1 v = q v} ψ) := by
  refine HopData.propagator_cut (fun k c ↦ forall_congr' fun v ↦ ?_) r ψ
  cases k with
  | inl p =>
    change Λ.divergence (c.2 + (plaq p).2.flow) v - occNum c.1 v = q v ↔ _
    rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
  | inr e =>
    change Λ.divergence (c.2 + Pi.single e (occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e))) v -
      occNum (swapOcc (Λ.src e) (Λ.dst e) c.1) v = q v ↔ _
    have h : occNum (swapOcc (Λ.src e) (Λ.dst e) c.1) v = occNum c.1 v +
        Λ.divergence (Pi.single e (occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e))) v := by
      rw [Lattice.divergence_single]
      by_cases hs : Λ.src e = v
      · subst hs
        rw [occNum_swapOcc_left]
        by_cases hd : Λ.dst e = Λ.src e <;> simp [hd]
      · by_cases hd : Λ.dst e = v
        · subst hd
          simp [occNum_swapOcc_right, hs]
        · simp [occNum, swapOcc, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs) (Ne.symm hd), hs, hd]
    rw [Lattice.divergence_add, h, add_sub_add_right_eq_sub]

/-- **The flux of a link spreads at a finite rate.** Let the link `e` lie in at most `n` plaquettes,
each passing it at most once, with hopping amplitude `|t_e| ≤ κ`. For every state `ψ` supported on
`|l_e| < a`, whatever its energy, the part of `U(r) ψ` with `|l_e| ≥ a + D` has norm at most
`√2 exp(sinh(1) (n / g² + 2κ) |r| - D) ‖ψ‖`. -/
theorem norm_cut_propagator_le {e : E} (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ} (hκ : ‖t e‖ ≤ κ)
    {a : ℤ} {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} (h0 : ∀ c, a ≤ |c.2 e| → ψ c = 0) (D : ℕ) (r : ℝ) :
    ‖cut {c | a + D ≤ |c.2 e|} ((hopData Λ plaq g m t).propagator r ψ)‖ ≤
      √2 * Real.exp (Real.sinh 1 * (n / g ^ 2 + 2 * κ) * |r| - D) * ‖ψ‖ := by
  refine ((isFluxCoordinate (g := g) (m := m) e hflow hn hκ).norm_cut_propagator_le h0 D r).trans
    (le_of_eq ?_)
  congr 4
  ring

end FluxMatter

end LGT
