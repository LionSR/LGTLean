/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpinRepresentative

/-!
# The number of the states of an `SU(2)` link and its partition function

Let `b` be a basis of the wave functions of an `SU(2)` link that diagonalizes the electric energy,
`E² b_k = ev_k b_k`. Every `ev_k` is `j (j + 1)` for a spin `j = J/2`, and at most `(J + 1)²` basis
vectors have this value (`LGT.SU2Irreps.exists_spin_of_eigenbasis`). Hence the partition function
of the link is finite at every `β > 0`, with a bound that does not depend on the basis:

`Σ_k e^{-β ev_k} ≤ Σ_J (J + 1)² e^{-β J (J + 2) / 4}`

(`LGT.SU2Irreps.sum_exp_neg_le`, `LGT.SU2Irreps.summable_exp_neg`).

*Proof.* In the spin basis `E²` multiplies the block of spin `J/2`, the `(J + 1) × (J + 1)`
matrices, by `j (j + 1)`, and these values are different for different `J`. So an eigenvector lies
in one block.
-/

open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

open RepFunctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ}
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

/-- The values `j (j + 1)`, `j = J / 2`, of different spins are different. -/
theorem spinValue_injective : Function.Injective fun J : ℕ ↦ (J * (J + 2) / 4 : ℝ) := by
  intro J K h
  have h1 : (J * (J + 2) : ℝ) = K * (K + 2) := by
    have : (J * (J + 2) / 4 : ℝ) = K * (K + 2) / 4 := h
    linarith
  have h2 : J * (J + 2) = K * (K + 2) := by exact_mod_cast h1
  nlinarith [lt_trichotomy J K]

include hT hev in
/-- **The spins of an eigenbasis of the electric energy.** The basis vector `b k` has the value
`j (j + 1)` for `j = J k / 2`, and at most `(m + 1)²` basis vectors have `J k = m`. -/
theorem exists_spin_of_eigenbasis : ∃ J : κ → ℕ, (∀ k, ev k = J k * (J k + 2) / 4) ∧
    ∀ (m : ℕ) (s : Finset κ), (∀ k ∈ s, J k = m) → s.card ≤ (m + 1) ^ 2 := by
  classical
  set Ψ : κ → RepBasis.Space fun k : ℕ ↦ Fin (k + 1) := fun k ↦ spinFunctionEquiv.symm (b k)
    with hΨ
  have hli : LinearIndependent ℂ Ψ :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 spinFunctionEquiv.symm.injective)
  have hval (k : κ) (J : ℕ) (hJ : Ψ k J ≠ 0) : ev k = J * (J + 2) / 4 := by
    have h1 : RepBasis.electric (fun k : ℕ ↦ (k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) (Ψ k) =
        (ev k : ℂ) • Ψ k := spinFunctionEquiv.injective (by
      rw [casimir_spinFunctionEquiv hT, map_smul, hΨ, LinearEquiv.apply_symm_apply, hev])
    have h2 := congrArg (fun Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1) ↦ Φ J) h1
    simp only [RepBasis.electric_apply, DFinsupp.smul_apply] at h2
    have h3 := smul_left_injective ℂ hJ h2
    have h4 : ((J : ℂ) / 2 * ((J : ℂ) / 2 + 1)) = ((J * (J + 2) / 4 : ℝ) : ℂ) := by
      push_cast; ring
    exact (Complex.ofReal_injective (h4.symm.trans h3)).symm
  have hne (k : κ) : ∃ J, Ψ k J ≠ 0 := by
    by_contra h
    push Not at h
    exact hli.ne_zero k (DFinsupp.ext h)
  choose J hJ using hne
  refine ⟨J, fun k ↦ hval k _ (hJ k), fun m s hs ↦ ?_⟩
  have hsingle (k : s) : DFinsupp.lsingle (R := ℂ) m (Ψ k m) = Ψ k := by
    refine DFinsupp.ext fun K ↦ ?_
    by_cases hK : K = m
    · subst hK
      simp
    · rw [DFinsupp.lsingle_apply, DFinsupp.single_eq_of_ne hK]
      by_contra h
      have h1 := (hval k K (Ne.symm h)).symm.trans (hval k _ (hJ k))
      exact hK ((spinValue_injective h1).trans (hs k k.property))
  have h1 : LinearIndependent ℂ fun k : s ↦ Ψ k m := by
    refine LinearIndependent.of_comp (DFinsupp.lsingle (R := ℂ)
      (M := fun k : ℕ ↦ Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) m) ?_
    have h2 := hli.comp (fun k : s ↦ (k : κ)) Subtype.val_injective
    rwa [show (Ψ ∘ fun k : s ↦ (k : κ)) = _ from funext fun k ↦ (hsingle k).symm] at h2
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at h2
  rwa [sq]

/-- The sum `Σ_J (J + 1)² e^{-β J (J + 2) / 4}` converges for `β > 0`. -/
theorem summable_spin_exp {β : ℝ} (hβ : 0 < β) :
    Summable fun J : ℕ ↦ ((J : ℝ) + 1) ^ 2 * Real.exp (-(β * (J * (J + 2) / 4))) := by
  have h1 := ((summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul 2 (half_pos hβ))).mul_left (Real.exp (β / 2))
  refine Summable.of_nonneg_of_le (fun J ↦ by positivity) (fun J ↦ ?_) h1
  rw [mul_left_comm, ← Real.exp_add]
  push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : (0 : ℝ) ≤ J := J.cast_nonneg
  nlinarith [mul_nonneg hβ.le (mul_nonneg this this)]

include hT hev in
/-- **The partition function of an `SU(2)` link**: for every eigenbasis of the electric energy the
partial sums of `Σ_k e^{-β ev_k}` are at most `Σ_J (J + 1)² e^{-β J (J + 2) / 4}`. -/
theorem sum_exp_neg_le {β : ℝ} (hβ : 0 < β) (s : Finset κ) :
    ∑ k ∈ s, Real.exp (-(β * ev k)) ≤
      ∑' J : ℕ, ((J : ℝ) + 1) ^ 2 * Real.exp (-(β * (J * (J + 2) / 4))) := by
  classical
  obtain ⟨J, hJ, hcard⟩ := exists_spin_of_eigenbasis hT hev
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image J) fun k hk ↦ Finset.mem_image_of_mem J hk]
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
    ((summable_spin_exp hβ).sum_le_tsum (s.image J) fun _ _ ↦ by positivity)
  have h1 : ∀ k ∈ s.filter (fun k ↦ J k = m), Real.exp (-(β * ev k)) =
      Real.exp (-(β * (m * (m + 2) / 4))) := fun k hk ↦ by
    rw [hJ, (Finset.mem_filter.1 hk).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact_mod_cast hcard m _ fun k hk ↦ (Finset.mem_filter.1 hk).2

include hT hev in
/-- The partition function of an `SU(2)` link converges at every `β > 0`. -/
theorem summable_exp_neg {β : ℝ} (hβ : 0 < β) : Summable fun k ↦ Real.exp (-(β * ev k)) :=
  summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (sum_exp_neg_le hT hev hβ)

end SU2Irreps

end LGT

end
