/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeTerms
import LGTLean.Reduction.Digital.TruncatedSimulation

/-!
# Trotter errors of lattice gauge theory without a cutoff

Let `H = D + ∑_p (β_p tr W(p) + h.c.) + ∑_h (t_h ψ†_x W(h) ψ_y + h.c.)` be the Hamiltonian of a
lattice gauge theory with fermions on a finite lattice, with *all* values of the flux. The gauge
group is arbitrary, and `D = ∑_e F_e(l_e) + ∑_v F_v(n_v)` consists of the electric energies,
functions of a charge `l_e ∈ ℤ` of the link (the flux for `U(1)`, twice the spin for `SU(2)`), and
of the mass energies, functions of the number `n_v` of fermions at a vertex. This file bounds the
error of the product formulas over `D` and the rest of the Hamiltonian, the loops and the hopping
terms, on every state `x` in the domain of `D`:

* first order (`LGT.GaugeSystem.IsUnitary.norm_lieStep_iterate_sub_le`):
  `(1/2) ∑_i χ_i (‖F_i'(q_i) x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / N`;
* symmetric, second order (`LGT.GaugeSystem.IsUnitary.norm_strangStep_iterate_sub_le`):
  `K |t|³ / N²` with the constant `K` of `ManyBody.ChargeSteps.strangConstant`, which contains
  `‖F_i'(q_i) x‖` and `‖F_i'(q_i)² x‖`.

The sums are over the links and vertices `i`, `q_i` is the charge, `F'` the central difference,
`σ_i` a bound on half the second difference, and `χ_i` the total norm of the terms at `i`,
`2 n |β_p|` for a loop and `n |t_h|` for a hopping term with `n` the dimension of the
representation. The electric energies are any functions bounded from below with bounded second
differences. No cutoff appears, and for a state with bounded moments of the electric field on every
link the error is proportional to the size of the lattice.

**Scope restriction (paths):** closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as in `LGTLean/Reduction/Digital/TruncatedSimulation.lean`.

*Source.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `prefactor.tex`, for bounded operators.
The bounds for the unbounded electric energy are not in the source.
-/

open Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace LGT

namespace GaugeSystem

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
  (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {σ : E ⊕ V → ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ i)
  (hE : ∀ e, BddBelow (Set.range (F (.inl e)))) {B : ℤ} (hV : ∀ v k, |qV v k| ≤ B)
  {χ : E ⊕ V → ℝ} (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ i)
  {U W : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
  (hW : IsGeneratedBy b W (∑ a, fluxTerms S τ plaq β hop t a))

include h hqE hqV hplaq hhop hne hD hσ hE hV hχ hU hW

/-- **The first-order Trotter error of lattice gauge theory without a cutoff.** For the product
formula over the electric and mass energies and the loop and hopping terms, on every state `x` in
the domain of the energies: with `q_i` the flux of a link or the number of fermions at a vertex,
`F_i'` the central difference of the energy, `σ_i` a bound on half its second difference and `χ_i`
the total norm of the terms at `i`, the error of `N` steps is at most
`(1/2) ∑_i χ_i (‖F_i'(q_i) x‖ + σ_i (1 + 2 χ_i |T|) ‖x‖) T² / N`. -/
theorem norm_lieStep_iterate_sub_le
    (x : (diagonalFlow fun k ↦ ∑ i, F i (Sum.elim qE qV i k)).generatorGraph) (T : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N)
        (W (T / N) y))^[N] x.val.1 - U T x.val.1‖ ≤
      ChargeSteps.lieConstant b _ (fun i k ↦ centralDiff (F i) (Sum.elim qE qV i k)) σ χ x T *
        (|T| ^ 2 / N) :=
  (h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD).norm_lieStep_iterate_sub_le
    (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F) hσ
    (by rintro (e | v); exacts [.inl (hE e), .inr ⟨B, hV v⟩]) hU hW hχ x T hN

/-- **The second-order Trotter error of lattice gauge theory without a cutoff.** In the notation of
`LGT.GaugeSystem.IsUnitary.norm_lieStep_iterate_sub_le`, let a term act on at most `s` links and
vertices, with the sum of their `σ_i` at most `σ₀`, and let `χ_i ≤ χ₀`. The error of `N` symmetric
steps is at most `K |T|³ / N²`, with `K` the constant of `ManyBody.ChargeSteps.strangConstant` for
`L = s`, `s = σ₀` and `g = s χ₀`. -/
theorem norm_strangStep_iterate_sub_le {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s)
    {σ₀ : ℝ} (hσ₀ : ∀ a, ∑ i ∈ termSites plaq hop a, σ i ≤ σ₀) (hσ0 : 0 ≤ σ₀) {χ₀ : ℝ}
    (hχ₀ : ∀ i, χ i ≤ χ₀) (hχ0 : 0 ≤ χ₀)
    (x : (diagonalFlow fun k ↦ ∑ i, F i (Sum.elim qE qV i k)).generatorGraph) (T : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2)
        (W (T / N) (diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) y)))^[N]
          x.val.1 - U T x.val.1‖ ≤
      ChargeSteps.strangConstant b _ (fun i k ↦ centralDiff (F i) (Sum.elim qE qV i k)) σ χ
        s σ₀ (s * χ₀) x T * (|T| ^ 3 / N ^ 2) := by
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  refine hc.norm_strangStep_iterate_sub_le
    (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F) hσ
    (by rintro (e | v); exacts [.inl (hE e), .inr ⟨B, hV v⟩]) hU hW hχ (fun a ↦ ?_) (fun a ↦ ?_)
    hσ0 (fun a ↦ ?_) (by positivity) x T hN
  · simpa using hs a
  · simpa using hσ₀ a
  · refine le_of_eq_of_le (Finset.sum_congr ?_ fun _ _ ↦ rfl)
      (sum_not_disjoint_le plaq hop hc.nonneg (fun i ↦ (hχ i).trans (hχ₀ i)) hχ0 hs a)
    ext; simp

end IsUnitary

end GaugeSystem

end LGT

end
