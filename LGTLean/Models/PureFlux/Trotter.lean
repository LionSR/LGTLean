/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.Leakage
import LGTLean.Net.ProductFormula.QuadraticCharges

/-!
# Trotter errors of the untruncated `U(1)` theory

For the pure `U(1)` theory on a finite lattice of any kind, with all integer fluxes,
`H = ∑_e a_e (l_e - θ_e)² + ∑_p (β_p W_p + h.c.)`, `a_e ≥ 0`, this file bounds the error of the
product formulas over the electric and the magnetic energy
(`LGT.PureFlux.norm_lieStep_iterate_sub_le`, `LGT.PureFlux.norm_strangStep_iterate_sub_le`). The
numbers `θ_e` are a background field, the couplings may depend on the link, and the closed paths may
wind around a link several times. Compact QED is the case `a_e = g² / 2`, `θ = 0`,
`β_p = -1 / (2 g²)`, with paths around plaquettes.

The electric energy is unbounded, and every bound in terms of its norm diverges with a cutoff of the
fluxes. The bounds here have no cutoff. They hold for every state `ψ` in the domain of the electric
energy, in terms of the norms `‖(l_e - θ_e) ψ‖` and `‖(l_e - θ_e)² ψ‖` on each link, and of
`χ_e = 2 ∑_{p ∋ e} |β_p|`, the constant that also bounds the leakage of the flux of the link `e`.
The constants are sums over the links: for a state with bounded flux moments on each link the error
is proportional to the number of links.

They are a case of the theorems in `LGTLean/Net/ProductFormula/QuadraticCharges.lean`.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {G : Type*} [Group G]
  (χ : Multiplicative ℤ →* G →* ℂˣ) (u : ℤ) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  {a : E → ℝ} (θ : E → ℝ) (ha : ∀ e, 0 ≤ a e) {w : E → ℝ} (hw : ∀ e, 0 < w e)
  (hflow : ∀ p e, |(((plaq p).2.flow e • u : ℤ) : ℝ)| ≤ w e)

include ha hw hflow

/-- **The pure `U(1)` theory has a quadratic energy of charges**, the fluxes of the links. -/
theorem quadraticCharges : QuadraticCharges (fluxBasis ℤ E)
    (hermitianHamiltonian χ u hc Λ plaq β fun e l ↦ a e * ((l : ℝ) - θ e) ^ 2)
    (fun l ↦ ∑ e, a e * ((l e : ℝ) - θ e) ^ 2) (loopTerm u Λ plaq β) (fun p ↦ 2 * ‖β p‖)
    (fun e l ↦ (l e : ℝ)) w a θ 0
    fun e ↦ Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0 where
  add_terms := isDiagonalAddTerms χ u hc Λ plaq β _
  energy l := by simp
  nonneg := ha
  pos := hw
  step e p _ l j hj := by
    rcases ((isAdjointPair_raise _).smul (β p)).of_repr_add_ne_zero hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simpa using hflow p e
  eq_of_notMem e p hp l j hj := by
    have h0 : (plaq p).2.flow e = 0 := by simpa using hp
    rcases ((isAdjointPair_raise _).smul (β p)).of_repr_add_ne_zero hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [h0]

variable {U W : UnitaryFlow ℓ²(E → ℤ, ℂ)}
  (hU : IsGeneratedBy (fluxBasis ℤ E) U
    (hermitianHamiltonian χ u hc Λ plaq β fun e l ↦ a e * ((l : ℝ) - θ e) ^ 2))
  (hW : IsGeneratedBy (fluxBasis ℤ E) W (∑ p, loopTerm u Λ plaq β p))

include hU hW

/-- **The first-order Trotter error of the untruncated `U(1)` theory.** Let
`H = ∑_e a_e (l_e - θ_e)² + H_B`, `H_B = ∑_p (β_p W_p + h.c.)`, on integer fluxes, let the paths
change the flux of the link `e` by at most `w_e`, let `χ_e = 2 ∑_{p ∋ e} |β_p|`, and let `x` be in
the domain of the electric energy. The error of `N` steps `e^{-itH_E/N} e^{-itH_B/N}` is at most
`∑_e χ_e w_e a_e (2 ‖(l_e - θ_e) x‖ + w_e (1 + 2 χ_e |t|) ‖x‖) t² / (2 N)`. No cutoff of the fluxes
appears, and the constant is a sum over the links. -/
theorem norm_lieStep_iterate_sub_le
    (x : (diagonalFlow fun l : E → ℤ ↦ ∑ e, a e * ((l e : ℝ) - θ e) ^ 2).generatorGraph)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (fun l : E → ℤ ↦ ∑ e, a e * ((l e : ℝ) - θ e) ^ 2) (t / N)
        (W (t / N) y))^[N] x.val.1 - U t x.val.1‖ ≤
      (∑ e, (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * (w e * a e) *
        (2 * ‖graphMul (fluxBasis ℤ E) _ (fun l ↦ (l e : ℝ) - θ e) x‖ +
          w e * (1 + 2 * (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * |t|) * ‖x.val.1‖)) / 2 *
        (|t| ^ 2 / N) :=
  (quadraticCharges χ u hc Λ plaq β θ ha hw hflow).norm_lieStep_iterate_sub_le hU hW x t hN

/-- **The second-order Trotter error of the untruncated `U(1)` theory.** In the notation of
`LGT.PureFlux.norm_lieStep_iterate_sub_le`, let a path change the flux of at most `L` links, with
the sum of `w_e² a_e` over them at most `s`, and let the paths with a link in common with a given
one have total norm `∑ 2 |β_p|` at most `γ`. The error of `N` steps
`e^{-itH_E/2N} e^{-itH_B/N} e^{-itH_E/2N}` is at most `(K₂ / 12 + K₁ / 24) |t|³ / N²`, with
* `K₂ = 4 γ ∑_e χ_e w_e a_e (‖(l_e - θ_e) x‖ + w_e (1 + 2 χ_e |t|) ‖x‖)`,
* `K₁ = ∑_e χ_e (4 L w_e² a_e² (‖(l_e - θ_e)² x‖ + 2 w_e χ_e |t| ‖(l_e - θ_e) x‖ +
  w_e² χ_e |t| (χ_e |t| + 1) ‖x‖) + s w_e a_e (4 ‖(l_e - θ_e) x‖ + w_e (1 + 4 χ_e |t|) ‖x‖))`. -/
theorem norm_strangStep_iterate_sub_le {L : ℕ}
    (hL : ∀ p, (Finset.univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ L) {s : ℝ}
    (hs : ∀ p, ∑ e with (plaq p).2.flow e ≠ 0, w e ^ 2 * a e ≤ s) (hs0 : 0 ≤ s) {γ : ℝ}
    (hγ : ∀ p, ∑ p' with ∃ e, (plaq p).2.flow e ≠ 0 ∧ (plaq p').2.flow e ≠ 0, 2 * ‖β p'‖ ≤ γ)
    (hγ0 : 0 ≤ γ)
    (x : (diagonalFlow fun l : E → ℤ ↦ ∑ e, a e * ((l e : ℝ) - θ e) ^ 2).generatorGraph)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (fun l : E → ℤ ↦ ∑ e, a e * ((l e : ℝ) - θ e) ^ 2) (t / N / 2)
        (W (t / N) (diagonalFlow (fun l : E → ℤ ↦ ∑ e, a e * ((l e : ℝ) - θ e) ^ 2)
          (t / N / 2) y)))^[N] x.val.1 - U t x.val.1‖ ≤
      ((4 * γ * ∑ e, (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * (w e * a e) *
          (‖graphMul (fluxBasis ℤ E) _ (fun l ↦ (l e : ℝ) - θ e) x‖ +
            w e * (1 + 2 * (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * |t|) * ‖x.val.1‖)) / 12 +
        (∑ e, (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) *
          (4 * L * (w e * a e) ^ 2 *
              (‖graphMul (fluxBasis ℤ E) _ (fun l ↦ ((l e : ℝ) - θ e) ^ 2) x‖ +
              2 * w e * (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * |t| *
                ‖graphMul (fluxBasis ℤ E) _ (fun l ↦ (l e : ℝ) - θ e) x‖ +
              w e ^ 2 * (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * |t| *
                ((∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * |t| + 1) * ‖x.val.1‖) +
            s * (w e * a e) * (4 * ‖graphMul (fluxBasis ℤ E) _ (fun l ↦ (l e : ℝ) - θ e) x‖ +
              w e * (1 + 4 * (∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖) * |t|) *
                ‖x.val.1‖))) / 24) * (|t| ^ 3 / N ^ 2) := by
  classical
  -- the loops commute
  have h1 : ∀ p p', Commute (loopTerm u Λ plaq β p') (loopTerm u Λ plaq β p) := fun p p' ↦ by
    have h1 : ∀ w w' : E → ℤ, Commute (raise (𝕜 := ℂ) w) (raise w') := fun w w' ↦ by
      rw [Commute, SemiconjBy, raise_mul_raise, raise_mul_raise, add_comm]
    simp only [loopTerm, ← raise_neg]
    exact (((h1 _ _).smul_right _).add_right ((h1 _ _).smul_right _)).smul_left _ |>.add_left
      ((((h1 _ _).smul_right _).add_right ((h1 _ _).smul_right _)).smul_left _)
  refine (quadraticCharges χ u hc Λ plaq β θ ha hw hflow).norm_strangStep_iterate_sub_le hU hW
    (L := L) (s := s) (g := γ) (fun p ↦ ?_) (fun p ↦ ?_) hs0 (fun p ↦ ?_) hγ0 x t hN
  · simpa using hL p
  · simpa using hs p
  · refine le_of_eq_of_le (Finset.sum_congr ?_ fun _ _ ↦ rfl) (hγ p)
    ext p'
    simp [h1 p p']

end PureFlux

end LGT

end
