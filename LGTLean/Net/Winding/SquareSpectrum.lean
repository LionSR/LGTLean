/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.AngularSpectrum
import LGTLean.Net.Winding.Response

/-!
# Many distinct momenta from one second moment

If a translated test has a large mean square on a box, its Fourier
weight is concentrated near the origin in both directions. The mean
response to local flips controls every mode. By distributing the
angular powers according to their squared norms we obtain many
distinct excited momenta even if each individual mode is small.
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

theorem HasMomentumStates.mono {C C' : ℝ} (h : HasMomentumStates H U T S E C u)
    (hle : C' ≤ C) : HasMomentumStates H U T S E C' u := by
  obtain ⟨m, v, l, z, w, hm, ho, hi, hs⟩ := h
  exact ⟨m, v, l, z, w, hle.trans hm, ho, hi, hs⟩

private theorem shortArc_mono {k : ℕ} (h : k ≤ R) : shortArc N R ⊆ shortArc N k := by
  intro p hp
  rw [mem_shortArc] at hp ⊢
  exact lt_of_le_of_lt (by gcongr) hp

/-- Order, first differences and a bound on the response of each
Fourier mode give resolved excited eigenstates. -/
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

/-- A single test of order in one window suffices. Here the estimate
on the mean squared change of the original observable is averaged over
translations and over the ground state, before choosing a momentum. -/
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
