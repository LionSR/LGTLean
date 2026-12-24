/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaugeElimination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Exactness of the `ℤ_M` truncation of the lattice Schwinger model

On an open chain of `L + 1` sites the flux that the Gauss law determines is a sum of at most
`L + 1` charges, so it is bounded. A gauge theory whose links carry a flux modulo `M` therefore
cannot be told apart, on the states selected by the Gauss law, from the theory with integer
flux, once `M` exceeds twice that bound: the two theories have the same effective Hamiltonian
of the matter.

The comparison is between two instances of one theorem, the elimination of the gauge field for
an arbitrary group of fluxes (`LGT.Schwinger.hamiltonian_comp_embed`). The electric energy of
the `ℤ_M` theory is `κ` times the square of the representative of the flux of least absolute
value.

This is the finite-dimensional form in which the lattice Schwinger model is used: the
effective Hamiltonian of arXiv:1305.3765v2, `eq:H` (lines 279–285), on which the computations
of that paper are done, is that of every `ℤ_M` theory with `M` large enough, and each of these
has finite-dimensional link spaces.

## Main definitions

* `LGT.Schwinger.fluxBound` — a bound on the flux determined by the Gauss law.

## Main results

* `LGT.Schwinger.abs_flux_le` — the flux of the Gauss law is bounded.
* `LGT.Schwinger.effectiveHamiltonian_congr` — the effective Hamiltonian depends on the electric
  energy only through its values on the fluxes that occur.
* `LGT.Schwinger.effectiveHamiltonian_zmod` — for `M` large, the effective Hamiltonian of the
  `ℤ_M` theory is that of the theory with integer flux.
* `LGT.Schwinger.zmodHamiltonian_comp_embed` — **exactness of the truncation**: the `ℤ_M` theory
  acts on its Gauss-law states as the effective Hamiltonian of the integer-flux theory.
-/

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {L : ℕ} (bg : Fin (L + 1) → ℤ)

theorem abs_chargeOf_le (s : ℤ) (o : Bool) : |chargeOf s o| ≤ |s| + 1 := by
  unfold chargeOf
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
    exact le_add_of_nonneg_right zero_le_one
  · simp only [↓reduceIte]
    calc |1 - s| ≤ |(1 : ℤ)| + |s| := abs_sub _ _
      _ = |s| + 1 := by rw [abs_one, add_comm]

/-- A bound on the absolute value of the flux that the Gauss law determines. -/
def fluxBound : ℤ :=
  ∑ k, (|bg k| + 1)

/-- The flux determined by the Gauss law is bounded, uniformly in the configuration and the
link. -/
theorem abs_flux_le (occ : Fin (L + 1) → Bool) (e : Fin L) : |flux bg occ e| ≤ fluxBound bg :=
  calc |flux bg occ e| ≤ ∑ k ∈ Finset.Iic (Fin.castSucc e), |charge bg occ k| :=
        by rw [flux, gaussFlux]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Iic (Fin.castSucc e), (|bg k| + 1) :=
        Finset.sum_le_sum fun k _ ↦ abs_chargeOf_le _ _
    _ ≤ fluxBound bg :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ by positivity

/-- The effective Hamiltonian depends on the electric energy only through its values on the
fluxes that the Gauss law produces. -/
theorem effectiveHamiltonian_congr {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
    (u₁ : Λ₁) (u₂ : Λ₂) (x : 𝕜) (f₁ : Λ₁ → 𝕜) (f₂ : Λ₂ → 𝕜) (m : Fin (L + 1) → 𝕜)
    (h : ∀ occ e, f₁ (fluxIn u₁ bg occ e) = f₂ (fluxIn u₂ bg occ e)) :
    effectiveHamiltonian u₁ bg x f₁ m = effectiveHamiltonian u₂ bg x f₂ m := by
  unfold effectiveHamiltonian
  congr 2
  funext occ
  exact Finset.sum_congr rfl fun e _ ↦ h occ e

/-- For `M` larger than twice the bound on the flux, the effective Hamiltonian of the theory with
flux modulo `M` and electric energy `κ` times the square of the least representative is the
effective Hamiltonian of the theory with integer flux and electric energy `κ l²`. -/
theorem effectiveHamiltonian_zmod (M : ℕ) (hM : 2 * fluxBound bg < M) (x κ : 𝕜)
    (m : Fin (L + 1) → 𝕜) :
    effectiveHamiltonian (1 : ZMod M) bg x (fun z ↦ κ * (z.valMinAbs : 𝕜) ^ 2) m =
      effectiveHamiltonian (1 : ℤ) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m := by
  have hM0 : NeZero M := ⟨fun h ↦ by
    have h0 : (0 : ℤ) ≤ fluxBound bg := Finset.sum_nonneg fun k _ ↦ by positivity
    rw [h] at hM
    simp only [Nat.cast_zero] at hM
    omega⟩
  refine effectiveHamiltonian_congr bg _ _ x _ _ m fun occ e ↦ ?_
  have hb := abs_le.mp (abs_flux_le bg occ e)
  have hv : ((flux bg occ e : ℤ) : ZMod M).valMinAbs = flux bg occ e :=
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by
      constructor
      · omega
      · omega⟩
  simp only [fluxIn, zsmul_one, hv, smul_eq_mul, mul_one]

/-- **Exactness of the `ℤ_M` truncation.** For `M` larger than twice the bound on the flux, the
lattice Schwinger model with flux modulo `M` acts on the states selected by the Gauss law as the
effective Hamiltonian of the model with integer flux: on these states the truncated theory and
the untruncated `U(1)` theory have the same matter Hamiltonian. -/
theorem zmodHamiltonian_comp_embed (M : ℕ) (hM : 2 * fluxBound bg < M)
    (χ : Multiplicative (ZMod M) →* G →* 𝕜ˣ) {c : G →* 𝕜ˣ}
    (hc : χ (Multiplicative.ofAdd 1) = c) (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian χ 1 hc bg x (fun z ↦ κ * (z.valMinAbs : 𝕜) ^ 2) m ∘ₗ embed 𝕜 (1 : ZMod M) bg =
      embed 𝕜 (1 : ZMod M) bg ∘ₗ
        effectiveHamiltonian (1 : ℤ) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m := by
  rw [hamiltonian_comp_embed, effectiveHamiltonian_zmod bg M hM]

/-- The exactness of the truncation for the link of flux modulo `M` built from a character whose
`M`-th power is trivial: the hypothesis of `LGT.Schwinger.zmodHamiltonian_comp_embed` on the
pairing is satisfied. -/
theorem zmodLink_hamiltonian_comp_embed (M : ℕ) (hM : 2 * fluxBound bg < M) (c : G →* 𝕜ˣ)
    (hcM : c ^ M = 1) (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    hamiltonian (zmodPairing M c hcM) 1 (zmodPairing_one M c hcM) bg x
          (fun z ↦ κ * (z.valMinAbs : 𝕜) ^ 2) m ∘ₗ embed 𝕜 (1 : ZMod M) bg =
      embed 𝕜 (1 : ZMod M) bg ∘ₗ
        effectiveHamiltonian (1 : ℤ) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m :=
  zmodHamiltonian_comp_embed bg M hM _ _ x κ m

end Schwinger

end LGT

end
