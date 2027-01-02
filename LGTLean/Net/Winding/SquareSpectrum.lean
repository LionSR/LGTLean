/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.AngularSpectrum
import LGTLean.Net.Winding.Response

/-!
# Many excited states with distinct momenta from long-range order

Let `H` be a Hamiltonian on `ℓ²(Ω)`, `Ω` a finite set of spin configurations, with simple ground
state `ψ` and energy `E` (`LGT.Winding.IsFlipHamiltonian`), which commutes with two translations
`T` and `S`, and let `T^L` be the global spin flip `U`. Let `B_{jk}`, `j, k ∈ ℤ/N`, be functions
bounded by one, odd under `U` and permuted by the translations, and let `e` bound the sum over the
flips of `∑_x |ψ(x)|² (E_{jk} |B_{jk}(τ_a x) - B_{jk}(x)|)²`. Suppose that the average of `B` over
a square of side `n` has second moment at least `d > 0` in the state `ψ`. If `M ≤ R ≤ N`,
`R² ≤ d n² / 64` and

`(16 b e / d) (M² + (4N/R)²) ≤ u`,

then `H` has at least `M/14` orthonormal excited eigenstates, invariant under `U`, with distinct
pairs of momenta and energies in `(E, E + u]`.

Half of the second moment is carried by Fourier modes with small momenta
(`LGT.Winding.mass_shortArc`). The mode `p` contributes its angular powers up to a number whose
square is proportional to its weight (`LGT.Winding.exists_lengths`), and the resulting momenta are
counted in `LGT.Winding.IsFlipHamiltonian.exists_angular_spectrum`. No single mode needs to be
large.

## Main results

* `LGT.Winding.IsFlipHamiltonian.exists_square_spectrum`: the statement for a slowly varying
  family.
* `LGT.Winding.IsFlipHamiltonian.exists_window_spectrum`: the statement for averages over squares.
-/

open Finset AddChar
open scoped InnerProductSpace BigOperators

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T S : Equiv.Perm Ω} {b E u : ℝ}
  {L N : ℕ} [NeZero N]
  {B : ZMod N → ZMod N → Ω → ℂ}
  {n M R : ℕ} {e d s : ℝ}

/-- The property of having at least `C` states with distinct momenta is monotone in `C`. -/
theorem HasMomentumStates.mono {C C' : ℝ} (h : HasMomentumStates H U T S E C u)
    (hle : C' ≤ C) : HasMomentumStates H U T S E C' u := by
  obtain ⟨m, v, l, z, w, hm, ho, hi, hs⟩ := h
  exact ⟨m, v, l, z, w, hle.trans hm, ho, hi, hs⟩

private theorem shortArc_mono {k : ℕ} (h : k ≤ R) : shortArc N R ⊆ shortArc N k := by
  intro p hp
  rw [mem_shortArc] at hp ⊢
  exact lt_of_le_of_lt (by gcongr) hp

/-- Let `B_{jk}` be odd under `U`, permuted by both translations, with second moment at least
`d > 0` and differences at most `s` in both directions, and let `response ψ τ f ≤ e` for each
Fourier mode `f` of `B`. If `M ≤ R ≤ N`, `0 < R`, `2 (2Rs)² ≤ d/2` and
`(16 b e / d) (M² + (4N/R)²) ≤ u`, then `H` has at least `M/14` orthonormal eigenstates, invariant
under `U`, with distinct pairs of momenta and energies in `(E, E + u]`. -/
theorem IsFlipHamiltonian.exists_square_spectrum
    (A : IsFlipHamiltonian H ψ U τ b E)
    (hT : ∀ x, ψ (T x) = ψ x) (hS : ∀ x, ψ (S x) = ψ x)
    (ht : ∀ x, T^[L] x = U x) (hHT : PreservesMomenta H T) (hHS : PreservesMomenta H S)
    (hτ : ∀ a, Function.Involutive (τ a)) (hb : 0 ≤ b)
    (h₁ : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (ho : ∀ j k x, B j k (U x) = -B j k x)
    (hn : ‖ψ‖ = 1) (hm : d ≤ ‖trial ψ (B 0 0)‖ ^ 2)
    (hs : ∀ j k x, ‖B (j + 1) k x - B j k x‖ ≤ s)
    (hs' : ∀ j k x, ‖B j (k + 1) x - B j k x‖ ≤ s)
    (hcut : 2 * (2 * (R : ℝ) * s) ^ 2 ≤ d / 2)
    (hv : ∀ p, response ψ τ (planeMode B p) ≤ e)
    (hM : M ≤ R) (hR : 0 < R) (hN : R ≤ N) (hd : 0 < d)
    (hu : 16 * b * e / d * ((M : ℝ) ^ 2 + (4 * (N : ℝ) / R) ^ 2) ≤ u) :
    HasMomentumStates H U T S E ((M : ℝ) / 14) u := by
  have ha (j k) : d ≤ ‖trial ψ (B j k)‖ ^ 2 :=
    ordered_shift (A := fun l ↦ B l k) hT (fun l ↦ h₁ l k) (ordered_shift hS (h₂ 0) hm k) j
  have hc := mass_shortArc hn ha hs hs' hcut
  let c := 4 * ((M : ℝ) ^ 2 + (4 * (N : ℝ) / R) ^ 2) / d
  have hcp : 0 ≤ c := by unfold c; positivity
  obtain ⟨I, K, hK, hI⟩ := exists_lengths (fun p ↦ ‖trial ψ (planeMode B p)‖ ^ 2)
    hR hN (fun _ ↦ sq_nonneg _) hc hcp (by unfold c; rw [div_mul_cancel₀ _ hd.ne'])
  refine HasMomentumStates.mono (A.exists_angular_spectrum hT hS ht hHT hHS hτ hb h₁ h₂ ho
    I K ?_ (fun p hp ↦ (hI p hp).2.1) ?_) ?_
  · intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp (hI p hp).1
    have hsub := shortArc_mono (N := N) ((hI p hp).2.2.1.trans hM)
    exact mem_product.mpr ⟨hsub hx, hsub hy⟩
  · intro p hp
    have hKp := (hI p hp).2.2.2
    have h := response_nonneg ψ τ (planeMode B p)
    calc
      _ ≤ 4 * b * (c * ‖trial ψ (planeMode B p)‖ ^ 2) * e := by gcongr; exact hv p
      _ = 16 * b * e / d * ((M : ℝ) ^ 2 + (4 * (N : ℝ) / R) ^ 2) *
          ‖trial ψ (planeMode B p)‖ ^ 2 := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hK) (by norm_num)

/-- Let `|B_{jk}| ≤ 1` be odd under `U` and permuted by both translations, with the average over a
square of side `n` of second moment at least `d > 0`, and let
`∑_{a,x} |ψ(x)|² (E_{jk} |B_{jk}(τ_a x) - B_{jk}(x)|)² ≤ e`. If `M ≤ R ≤ N`, `0 < R`,
`R² ≤ d n² / 64` and `(16 b e / d) (M² + (4N/R)²) ≤ u`, then `H` has at least `M/14` orthonormal
eigenstates, invariant under `U`, with distinct pairs of momenta and energies in `(E, E + u]`. -/
theorem IsFlipHamiltonian.exists_window_spectrum
    (A : IsFlipHamiltonian H ψ U τ b E)
    (hT : ∀ x, ψ (T x) = ψ x) (hS : ∀ x, ψ (S x) = ψ x)
    (ht : ∀ x, T^[L] x = U x) (hHT : PreservesMomenta H T) (hHS : PreservesMomenta H S)
    (hτ : ∀ a, Function.Involutive (τ a)) (hb : 0 ≤ b)
    (h₁ : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (ho : ∀ j k x, B j k (U x) = -B j k x)
    (hn : ‖ψ‖ = 1) (hside : 0 < n) (hB : ∀ j k x, ‖B j k x‖ ≤ 1)
    (hm : d ≤ ‖trial ψ (spatialWindow n B 0 0)‖ ^ 2)
    (hsep : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64)
    (hv : ∑ a, ∑ x, ‖ψ x‖ ^ 2 * (𝔼 j, 𝔼 k, ‖B j k (τ a x) - B j k x‖) ^ 2 ≤ e)
    (hM : M ≤ R) (hR : 0 < R) (hN : R ≤ N) (hd : 0 < d)
    (hu : 16 * b * e / d * ((M : ℝ) ^ 2 + (4 * (N : ℝ) / R) ^ 2) ≤ u) :
    HasMomentumStates H U T S E ((M : ℝ) / 14) u := by
  refine A.exists_square_spectrum hT hS ht hHT hHS hτ hb (window_translate₁ n h₁)
    (window_translate₂ n h₂) ?_ hn hm (difference_window₁ hside hB)
    (difference_window₂ hside hB) ?_ (fun p ↦ planeMode_window_response hside p hv)
    hM hR hN hd hu
  · simp only [spatialWindow, ho, expect_neg_distrib, implies_true]
  field_simp
  linarith only [hsep]

end LGT.Winding
