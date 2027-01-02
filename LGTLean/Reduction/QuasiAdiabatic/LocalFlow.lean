/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.Flow
import LGTLean.Reduction.QuasiAdiabatic.Locality

/-!
# The quasi-adiabatic flow along the strength of an interaction

Let `H(s) = W + Σ_v D_v + s Σ_k h_k`, `0 ≤ s ≤ 1`, have a gap `Δ` above the least point of its
spectrum, where `W` commutes with all `D_v` and `h_k`, for instance an energy for the violation of
Gauss' law. The terms `W` and `D_v` may have any norm.

* `ManyBody.LocalNet.Interaction.sum_termGenerator` — the generator of the flow is the sum of the
  generators of the terms `h_k`, and `W` does not enter it.
* `ManyBody.LocalNet.Interaction.exists_unitary_intertwining` — the flow carries the spectral
  subspace of `H(0)` into the one of `H(s)`, up to an error that is linear in the number of terms
  and decays with `e^{-Δ² σ² / 2}`.
* `ManyBody.LocalNet.Interaction.norm_propagator_sub_local_le` — the error of the restriction of the
  generators to balls.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Finset
open scoped NNReal

noncomputable section

namespace ManyBody

namespace LocalNet

namespace Interaction

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
  [DecidableEq K] {S : K → Finset V} {𝔄 : LocalNet ℂ V 𝒜} {D : V → 𝒜} {Φ : 𝔄.Interaction S}
  {n q : ℕ} {J Δ : ℝ} {σ : ℝ≥0} {E : ℝ → ℝ} {U U' : ℝ → 𝒜} {W : 𝒜}

omit [DecidableEq V] [DecidableEq K] in
theorem hasDerivAt_pathHamiltonian (D : V → 𝒜) (Φ : 𝔄.Interaction S) (s : ℝ) :
    HasDerivAt (Φ.pathHamiltonian D) Φ.hamiltonian s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • Φ.hamiltonian) ((1 : ℂ) • Φ.hamiltonian) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).smul_const Φ.hamiltonian
  rw [one_smul] at h1
  exact h1.const_add _

omit [DecidableEq V] [DecidableEq K] in
/-- The path `W + Σ_v D_v + s Σ_k h_k` with a gap for all `0 ≤ s ≤ 1`. -/
theorem isGappedPath
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasGapAbove (W + Φ.pathHamiltonian D s) (E s) Δ) :
    IsUniformlyGappedPath (fun s ↦ W + Φ.pathHamiltonian D s) (fun _ ↦ Φ.hamiltonian) E Δ where
  hasGapAbove := hgap
  hasDerivWithinAt s _ := ((hasDerivAt_pathHamiltonian D Φ s).const_add W).hasDerivWithinAt
  continuousOn := continuousOn_const

omit [DecidableEq V] [DecidableEq K] in
/-- **The generator of the flow** along `W + H(s)`, `H(s) = Σ_v D_v + s Σ_k h_k`, is the sum of the
generators of the terms, if `W` commutes with all `D_v` and `h_k`. -/
theorem sum_termGenerator (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) (hDs : ∀ v, IsSelfAdjoint (D v))
    (hWD : ∀ v, Commute W (D v)) (hWΦ : ∀ k, Commute W (Φ.term k)) (σ : ℝ≥0) (s : ℝ) :
    ∑ k, Φ.termGenerator D σ k s =
      quasiAdiabaticGenerator σ (W + Φ.pathHamiltonian D s) Φ.hamiltonian := by
  have h1 : Commute W Φ.hamiltonian := Commute.sum_right _ _ _ fun k _ ↦ hWΦ k
  have h2 : Commute W (Φ.pathHamiltonian D s) :=
    (Commute.sum_right _ _ _ fun v _ ↦ hWD v).add_right (h1.smul_right _)
  rw [quasiAdiabaticGenerator_add_of_commute σ h2 h1]
  exact (quasiAdiabaticGenerator_sum univ (isSelfAdjoint_pathHamiltonian hΦ hDs s) Φ.term).symm

omit [DecidableEq V] [DecidableEq K] in
theorem continuous_pathHamiltonian (D : V → 𝒜) (Φ : 𝔄.Interaction S) :
    Continuous (Φ.pathHamiltonian D) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_pathHamiltonian D Φ s).continuousAt

omit [DecidableEq V] [DecidableEq K] in
theorem continuous_termGenerator (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))
    (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (k : K) : Continuous (Φ.termGenerator D σ k) := by
  rw [← continuousOn_univ]
  exact continuousOn_quasiAdiabaticGenerator σ
    (fun s _ ↦ isSelfAdjoint_pathHamiltonian hΦ hDs s)
      (continuous_pathHamiltonian D Φ).continuousOn continuousOn_const

omit [Fintype V] in
/-- **The local generators depend on `s` with the Lipschitz constant** `σ² J² |B|`, `|B|` the number
of terms in the ball. -/
theorem norm_localGenerator_sub_le (hΦ : Φ.IsUniform n q J) (hDs : ∀ v, IsSelfAdjoint (D v))
    (σ : ℝ≥0) (R : ℕ) (k : K) (s s' : ℝ) :
    ‖Φ.localGenerator D σ R k s' - Φ.localGenerator D σ R k s‖ ≤
      σ ^ 2 * J ^ 2 * (ball S (S k) R).card * |s' - s| := by
  have hJ := hΦ.bound_nonneg
  have h1 := norm_quasiAdiabaticGenerator_sub_le (σ := σ)
    (isSelfAdjoint_ballHamiltonian hΦ.isSelfAdjoint_term hDs (S k) R s)
    (isSelfAdjoint_ballHamiltonian hΦ.isSelfAdjoint_term hDs (S k) R s') (Φ.term k) (Φ.term k)
  rw [sub_self, norm_zero, mul_zero, zero_add] at h1
  have h2 : Φ.ballHamiltonian D (S k) R s' - Φ.ballHamiltonian D (S k) R s =
      ((s' - s : ℝ) : ℂ) • Φ.hamiltonianOn (ball S (S k) R) := by
    rw [ballHamiltonian, ballHamiltonian, add_sub_add_left_eq_sub, ← sub_smul, Complex.ofReal_sub]
  have h3 : ‖Φ.hamiltonianOn (ball S (S k) R)‖ ≤ (ball S (S k) R).card * J := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hΦ.norm_term_le j).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h4 := hΦ.norm_term_le k
  calc _ ≤ (σ : ℝ) ^ 2 * (|s' - s| * ((ball S (S k) R).card * J) * J) := by gcongr
    _ = _ := by ring

omit [Fintype V] in
theorem continuous_localGenerator (hΦ : Φ.IsUniform n q J) (hDs : ∀ v, IsSelfAdjoint (D v))
    (σ : ℝ≥0) (R : ℕ) (k : K) : Continuous (Φ.localGenerator D σ R k) := by
  have hJ := hΦ.bound_nonneg
  refine (LipschitzWith.of_dist_le_mul (K := ⟨σ ^ 2 * J ^ 2 * (ball S (S k) R).card,
    by positivity⟩) fun s' s ↦ ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  exact norm_localGenerator_sub_le hΦ hDs σ R k s s'

/-- The error of the restriction of all generators to balls. -/
theorem norm_sum_termGenerator_sub_le (hΦ : Φ.IsUniform n q J)
    (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v)) (σ : ℝ≥0) (R : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    ‖∑ k, Φ.termGenerator D σ k s - ∑ k, Φ.localGenerator D σ R k s‖ ≤
      Fintype.card K * (4 * (q * n) * J ^ 2 / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
        Real.exp ((y * σ) ^ 2 / 2)) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦
    norm_termGenerator_sub_localGenerator_le hΦ hD hDs σ R k hs hy).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_univ]

/-- **The flow with local generators.** The propagators of `Σ_k K_k(s)` and of the sum of the local
generators differ by at most `s |K| ε`, `ε` the bound of
`ManyBody.LocalNet.Interaction.norm_termGenerator_sub_localGenerator_le`. -/
theorem norm_propagator_sub_local_le (hΦ : Φ.IsUniform n q J)
    (hD : ∀ v, D v ∈ 𝔄.region {v}) (hDs : ∀ v, IsSelfAdjoint (D v)) {R : ℕ}
    (hU : IsPropagator (fun s ↦ ∑ k, Φ.termGenerator D σ k s) U)
    (hU' : IsPropagator (fun s ↦ ∑ k, Φ.localGenerator D σ R k s) U')
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    ‖U s - U' s‖ ≤ Fintype.card K * (4 * (q * n) * J ^ 2 / y ^ 2 *
      (2 * (q * n) ^ 2 * J / y) ^ R * Real.exp ((y * σ) ^ 2 / 2)) * s := by
  have hΦs := hΦ.isSelfAdjoint_term
  exact hU.norm_sub_le hU'
    (continuous_finsetSum _ fun k _ ↦ continuous_termGenerator hΦs hDs σ k).continuousOn
    (continuous_finsetSum _ fun k _ ↦ continuous_localGenerator hΦ hDs σ R k).continuousOn
    (fun s _ ↦ isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_termGenerator hΦs hDs σ k s)
    (fun s _ ↦ isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_localGenerator hΦs hDs σ R k s)
    (fun s hs ↦ norm_sum_termGenerator_sub_le hΦ hD hDs σ R hs hy) hs

omit [DecidableEq V] [DecidableEq K] in
/-- **The flow along the strength of an interaction.** Let `H(s) = Σ_v D_v + s Σ_k h_k` and let `W`
commute with all `D_v` and `h_k`. Let `W + H(s)` have the gap `Δ` above the least point of its
spectrum for all `0 ≤ s ≤ 1`, and let `‖h_k‖ ≤ J`. The propagator `U` of `Σ_k K_k(s)` agrees on the
spectral subspace of the least point `E(0)` with a unitary that carries it into the one of `E(s)`,
up to `s (|K| J / Δ) e^{-Δ² σ² / 2}`. -/
theorem exists_unitary_intertwining (hΦ : Φ.IsUniform n q J) (hDs : ∀ v, IsSelfAdjoint (D v))
    (hWD : ∀ v, Commute W (D v)) (hWΦ : ∀ k, Commute W (Φ.term k))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasGapAbove (W + Φ.pathHamiltonian D s) (E s) Δ)
    (hU : IsPropagator (fun s ↦ ∑ k, Φ.termGenerator D σ k s) U)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Y ∈ unitary 𝒜, Y * gapProjection (W + Φ.pathHamiltonian D 0) (E 0) =
        gapProjection (W + Φ.pathHamiltonian D s) (E s) * Y ∧
      ‖(U s - Y) * gapProjection (W + Φ.pathHamiltonian D 0) (E 0)‖ ≤
        Fintype.card K * J / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) * s := by
  simp only [sum_termGenerator hΦ.isSelfAdjoint_term hDs hWD hWΦ] at hU
  refine (isGappedPath hgap).exists_unitary_intertwining hU (fun _ _ ↦ ?_) hs
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ hΦ.norm_term_le j).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_univ]

end Interaction

end LocalNet

end ManyBody
