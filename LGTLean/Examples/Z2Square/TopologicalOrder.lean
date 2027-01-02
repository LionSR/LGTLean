/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingCriterionPhase
import LGTLean.Examples.IsingLowSpectrum
import LGTLean.Examples.Z2Square.DualFourier
import LGTLean.Examples.Z2Square.TorusLoops
import LGTLean.Net.SimpleTopEigenvalue

/-!
# Topological order of the `ℤ₂` gauge theory up to the critical point

`H = κ Σ_e (1 - X_e) - b Σ_p W_p`, `κ, b > 0`, on the gauge-invariant states of the `L × L` torus.

**Topological order** (`LGT.Z2.HasTopologicalOrder`): there are `C` and `c, g > 0` independent of
`L`, such that for all large `L` there are four linearly independent gauge-invariant eigenvectors
`ψ_s`, one for each pair of eigenvalues of the two 't Hooft loops, with energies in
`[E₀, E₀ + C L e^{-c L}]`, `E₀` the lowest energy, and every gauge-invariant eigenvector with an
energy below `E₀ + g` is a linear combination of the `ψ_s`.

* `LGT.Z2.hasTopologicalOrder_of_criterion` — this holds if the finite criterion
  `LGT.GroupElement.HasFiniteCriterion` holds at `(κ, -b/2)`: for infinitely many time steps the
  correlations of the dual spins from a point to the boundary of a set in a fixed space-time box
  add up to at most `1/2`, which implies exponential decay.
* `LGT.Z2.exists_sharp_topologicalOrder` — there is one number `l ∈ (0, ∞)` such that for every
  `a < l |β|` there is topological order at `κ = a`, `b = 2 |β|`, and the energy of two static
  charges is bounded, and for every `a > l |β|` the charges are confined linearly.

The charges are those of `LGT.GroupElement.exists_sharp_zeroTemperature_transition` for the
Hamiltonian `a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, with the group in the notation
`Multiplicative (ZMod 2)`. With the group as `{±1}` this is the Hamiltonian above, since
`tr U_p + h.c. = 2 W_p`; the lowest energies with and without charges in the two notations are
identified in `LGTLean/Examples/Z2Square/StaticCharges.lean`.

*Proof.* The duality of `LGTLean/Examples/Z2Square/TorusDuality.lean` maps the sector `s` to the
quantum Ising model with antiperiodic boundary conditions on the states that are invariant under
the flip of all spins. There is one eigenvalue near the bottom for each `s`
(`LGT.Ising.exists_low_spectrum`), and its eigenvector is invariant under the flip by the argument
of Perron and Frobenius (`Matrix.IsHermitian.top_comp_eq`).

**What is known.** For weak coupling and every `ℤ_N` the library has the degeneracy with explicit
constants in `LGTLean/Examples/TorusTopologicalDegeneracy.lean`. For weak local perturbations of
the toric code the stability of the four levels and of the gap is a theorem of arXiv:1001.0344.
See `docs/conjectures/toric_code_critical_point.md`.

**Scope.** Two space dimensions and the group `ℤ₂`. That the four levels split for `a > l |β|` is
`LGT.Z2.exists_sharp_phases` (`LGTLean/Examples/Z2Square/PhaseDiagram.lean`), for even `L`.
Nothing is said about `g` near the critical point.

## Main definitions

* `LGT.Z2.HasTopologicalOrder`, and `LGT.Z2.sectorEigenvalue`, `LGT.Z2.sectorState` for the
  eigenvalues and eigenstates of the dual Ising model in one sector.

## Main results

* `LGT.Z2.exists_levels` — the four levels on one torus from the spectra of the four Ising models.
* `LGT.Z2.hasTopologicalOrder_of_criterion`, `LGT.Z2.exists_sharp_topologicalOrder`.
-/

open LGT.GroupElement (sgn)
open Finset Filter LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

/-- **Topological order on the torus**: four levels that are exponentially close, one in each sector
of the 't Hooft loops, and a gap above them that is uniform in `L`. -/
def HasTopologicalOrder (κ b : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (E₀ : ℝ) (E : ℤˣ × ℤˣ → ℝ)
      (ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      LinearIndependent ℂ ψ ∧ E 1 = E₀ ∧
      (∀ s, ψ s ∈ (system (L := L)).physical ∧
        (couplings (L := L) κ b).interaction.hamiltonian (ψ s) = (E s : ℂ) • ψ s ∧
        (∀ w, tHooftLoop L w (ψ s) = ((sectorSign s w : ℤ) : ℂ) • ψ s) ∧
        E₀ ≤ E s ∧ E s ≤ E₀ + C * L * Real.exp (-(c * L))) ∧
      ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
        (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ →
          ∃ x : ℝ, μ = x ∧ E₀ ≤ x ∧ (x < E₀ + g → φ ∈ Submodule.span ℂ (Set.range ψ))

/-! ### The matrix of the twisted model -/

/-- For `b ≥ 0` the entries of `twistedMatrix J κ b` outside the diagonal are nonnegative. -/
theorem twistedMatrix_nonneg (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (κ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (U U' : (Fin 2 → ZMod L) → ℤ₂) (h : U ≠ U') : 0 ≤ twistedMatrix J κ b U U' := by
  refine GroupFold.realEnergy_nonneg (fun g hg ↦ ?_) hb _ U U' h
  rw [ClassHeat.laplace, ite_eq_right hg, zero_sub]
  exact neg_nonpos.2 ((isLaplaceWeight_cyclicWeight 2).nonneg g)

/-- The entries of `twistedMatrix J κ b` are invariant under the flip of all spins in both
indices. -/
theorem twistedMatrix_flipAll (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (κ b : ℝ)
    (U U' : (Fin 2 → ZMod L) → ℤ₂) :
    twistedMatrix J κ b (flipAll U) (flipAll U') = twistedMatrix J κ b U U' := by
  have h1 : ∀ (U : (Fin 2 → ZMod L) → ℤ₂) p, flipAll U p = Multiplicative.ofAdd 1 * U p :=
    fun _ _ ↦ rfl
  have h2 : ∀ g g' : ℤ₂, Multiplicative.ofAdd 1 * g * (Multiplicative.ofAdd 1 * g')⁻¹ =
      g * g'⁻¹ := by decide
  have h3 : ∀ g : ℤ₂, sgn (Multiplicative.ofAdd 1 * g) = -sgn g := fun g ↦ by
    have h4 : signEquiv (Multiplicative.ofAdd 1) = -1 := by decide
    rw [sgn, sgn, signEquiv_mul, h4]
    push_cast
    ring
  simp only [twistedMatrix, GroupFold.realEnergy, Matrix.of_apply, isingPotential, h1, h2, h3,
    mul_right_inj, neg_mul_neg, (flipAll (L := L)).injective.eq_iff]

/-- The state `x` is an eigenvector of the dual Hamiltonian in the sector `s` with eigenvalue `z`
if and only if its transform is an eigenvector of `twistedMatrix` with the boundary signs of `s`,
with eigenvalue `-z - b L²`. -/
theorem mulVec_dualFourier (s : ℤˣ × ℤˣ) (κ b : ℝ) (x : DualSpace (ZMod L × ZMod L)) (z : ℂ) :
    twistedDualHamiltonian s κ b x = z • x ↔
      ((twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b).map ((↑) : ℝ → ℂ)).mulVec
        (dualFourier x) = (-z - ((b * L ^ 2 : ℝ) : ℂ)) • dualFourier x := by
  rw [← dualFourier_injective.eq_iff, dualFourier_twistedDualHamiltonian, map_smul, sub_smul,
    neg_smul]
  constructor
  · intro h
    rw [← h]
    abel
  · intro h
    rw [h]
    abel

/-- The eigenvalues of the matrix of a sector. -/
def sectorEigenvalue (κ b : ℝ) (s : Fin 2 → ℤˣ) (i : (Fin 2 → ZMod L) → ℤ₂) : ℝ :=
  (isHermitian_twistedMatrix (l := L) (torusSign s) κ b).eigenvalues i

/-- A state of a sector with the transform given by an eigenvector of the matrix. -/
def sectorState (κ b : ℝ) (s : ℤˣ × ℤˣ) (i : (Fin 2 → ZMod L) → ℤ₂) : DualSpace (ZMod L × ZMod L) :=
  dualFourierEquiv.symm fun U ↦
    ((isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).eigenfunction i U : ℂ)

/-- The transform of `sectorState κ b s i` is the `i`-th eigenfunction of the matrix of the sector
`s`. -/
theorem dualFourier_sectorState (κ b : ℝ) (s : ℤˣ × ℤˣ) (i : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier (sectorState κ b s i) = fun U ↦
      ((isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).eigenfunction i U : ℂ) :=
  dualFourierEquiv.apply_symm_apply _

theorem sectorState_ne_zero (κ b : ℝ) (s : ℤˣ × ℤˣ) (i : (Fin 2 → ZMod L) → ℤ₂) :
    sectorState κ b s i ≠ 0 := fun h ↦ by
  have h1 := dualFourier_sectorState κ b s i
  rw [h, map_zero] at h1
  have h2 := (isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).sum_eigenfunction_mul
    i i
  rw [ite_eq_left rfl] at h2
  have h3 : ∀ U, (isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).eigenfunction i U
      = 0 := fun U ↦ Complex.ofReal_eq_zero.1 (congrFun h1 U).symm
  simp [h3] at h2

/-- The state `sectorState κ b s i` is an eigenvector of the dual Hamiltonian of the sector `s`,
with eigenvalue `-sectorEigenvalue - b L²`. -/
theorem twistedDualHamiltonian_sectorState (κ b : ℝ) (s : ℤˣ × ℤˣ)
    (i : (Fin 2 → ZMod L) → ℤ₂) :
    twistedDualHamiltonian s κ b (sectorState κ b s i) =
      ((-sectorEigenvalue κ b ![s.2, s.1] i - b * L ^ 2 : ℝ) : ℂ) • sectorState κ b s i := by
  rw [mulVec_dualFourier, dualFourier_sectorState]
  funext U
  have h1 := congrFun ((isHermitian_twistedMatrix (l := L)
    (torusSign ![s.2, s.1]) κ b).mulVec_eigenfunction i) U
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) h1
  push_cast at h2
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
  rw [h2, sectorEigenvalue]
  push_cast
  ring

/-- The lowest state is invariant under the flip of all spins. -/
theorem sectorState_mem {κ b : ℝ} (hb : 0 ≤ b) (s : ℤˣ × ℤˣ) {i₀ : (Fin 2 → ZMod L) → ℤ₂}
    (h₀ : ∀ i, i ≠ i₀ → sectorEigenvalue κ b ![s.2, s.1] i <
      sectorEigenvalue κ b ![s.2, s.1] i₀) : sectorState κ b s i₀ ∈ dualConstraint L := by
  refine mem_dualConstraint_of_even fun U ↦ ?_
  rw [dualFourier_sectorState]
  have h1 := (isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).top_comp_eq h₀
    (twistedMatrix_nonneg _ κ hb) flipAll (twistedMatrix_flipAll _ κ b) U
  dsimp only
  rw [h1]

/-- An eigenvector in a sector: its energy, and if this is low, it is the lowest state. -/
theorem eq_smul_sectorState {κ b : ℝ} (s : ℤˣ × ℤˣ) {x : DualSpace (ZMod L × ZMod L)}
    (hx : x ≠ 0) {z : ℂ} (h : twistedDualHamiltonian s κ b x = z • x) :
    ∃ i, z = ((-sectorEigenvalue (L := L) κ b ![s.2, s.1] i - b * L ^ 2 : ℝ) : ℂ) ∧
      ∀ i₀, (∀ j, j ≠ i₀ → sectorEigenvalue (L := L) κ b ![s.2, s.1] j <
        sectorEigenvalue (L := L) κ b ![s.2, s.1] i) → ∃ c : ℂ, x = c • sectorState κ b s i₀ := by
  rw [mulVec_dualFourier] at h
  have hf : dualFourier x ≠ 0 := fun h1 ↦ hx (dualFourier_injective (h1.trans (map_zero _).symm))
  obtain ⟨i, hi, h1⟩ := (isHermitian_twistedMatrix (l := L)
    (torusSign ![s.2, s.1]) κ b).eq_eigenvalue_of_complex hf h
  refine ⟨i, ?_, fun i₀ h2 ↦ ?_⟩
  · rw [sectorEigenvalue]
    push_cast at hi ⊢
    linear_combination -hi
  · obtain ⟨-, h3⟩ := h1 i₀ fun j hj ↦ by
      rw [hi, Complex.ofReal_re]
      exact h2 j hj
    refine ⟨(isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).coefficient
      (dualFourier x) i₀, dualFourier_injective ?_⟩
    rw [map_smul, dualFourier_sectorState]
    exact h3

/-! ### Four levels -/

/-- **Four levels on one torus**, from the spectra of the four twisted Ising models. Let `Λ` be the
largest eigenvalue with periodic boundary conditions, and in each sector let all eigenvalues be at
most `Λ`, one at least `Λ - Δ`, and the others at most `Λ - g`, `Δ < g`. Then the gauge theory has
four levels in `[E₀, E₀ + Δ]`, one in each sector, `E₀` the lowest energy, and all eigenvectors with
an energy below `E₀ + g` are combinations of them. -/
theorem exists_levels {κ b Λ Δ g : ℝ} (hb : 0 ≤ b) (hΔ : Δ < g)
    (hΛ : IsGreatest (Set.range (sectorEigenvalue (L := L) κ b 1)) Λ)
    (h : ∀ s : Fin 2 → ℤˣ, ∃ i₀, (∀ i, sectorEigenvalue (L := L) κ b s i ≤ Λ) ∧
      Λ - Δ ≤ sectorEigenvalue (L := L) κ b s i₀ ∧
        ∀ i, i ≠ i₀ → sectorEigenvalue (L := L) κ b s i ≤ Λ - g) :
    ∃ (E₀ : ℝ) (E : ℤˣ × ℤˣ → ℝ)
      (ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      LinearIndependent ℂ ψ ∧ E 1 = E₀ ∧
      (∀ s, ψ s ∈ (system (L := L)).physical ∧
        (couplings (L := L) κ b).interaction.hamiltonian (ψ s) = (E s : ℂ) • ψ s ∧
        (∀ w, tHooftLoop L w (ψ s) = ((sectorSign s w : ℤ) : ℂ) • ψ s) ∧
        E₀ ≤ E s ∧ E s ≤ E₀ + Δ) ∧
      ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
        (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ →
          ∃ x : ℝ, μ = x ∧ E₀ ≤ x ∧ (x < E₀ + g → φ ∈ Submodule.span ℂ (Set.range ψ)) := by
  choose i₀ hle hlow hgap using h
  have hlt : ∀ (s : ℤˣ × ℤˣ) i, i ≠ i₀ ![s.2, s.1] → sectorEigenvalue (L := L) κ b ![s.2, s.1] i <
      sectorEigenvalue (L := L) κ b ![s.2, s.1] (i₀ ![s.2, s.1]) := fun s i hi ↦ by
    linarith [hgap ![s.2, s.1] i hi, hlow ![s.2, s.1]]
  set y : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L) :=
    fun s ↦ sectorState κ b s (i₀ ![s.2, s.1]) with hy
  have hyc : ∀ s, y s ∈ dualConstraint L := fun s ↦ sectorState_mem hb s (hlt s)
  have hy0 : ∀ s, y s ≠ 0 := fun s ↦ sectorState_ne_zero κ b s _
  have hH := fun s x ↦ LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s κ b) x
  simp only [LinearMap.comp_apply] at hH
  have hone : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
    funext i
    fin_cases i <;> rfl
  refine ⟨-Λ - b * L ^ 2, fun s ↦ -sectorEigenvalue (L := L) κ b ![s.2, s.1] (i₀ ![s.2, s.1]) -
    b * L ^ 2, fun s ↦ torusDualityMap s (y s), ?_, ?_, fun s ↦ ⟨?_, ?_, fun w ↦ ?_, ?_, ?_⟩,
      fun φ hφ hφ0 μ hμ ↦ ?_⟩
  · -- independence
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h1 := torusDualitySum_eq_zero (x := fun s ↦ c s • y s)
      (fun s ↦ Submodule.smul_mem _ _ (hyc s)) (by
        rw [torusDualitySum_apply]
        simpa only [map_smul] using hc)
    exact (smul_eq_zero.1 (congrFun h1 s)).resolve_right (hy0 s)
  · -- the ground state of the periodic model
    dsimp only
    rw [hone]
    obtain ⟨j, hj⟩ := hΛ.1
    have h1 : j = i₀ 1 := by
      by_contra h2
      have h3 := hgap 1 j h2
      have h4 := hlow 1
      have h5 := hle 1 (i₀ 1)
      linarith
    rw [← h1, hj]
  · exact torusDualityMap_mem_physical s _
  · rw [hH, hy, twistedDualHamiltonian_sectorState, map_smul]
  · exact LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap w s) (y s)
  · linarith [hle ![s.2, s.1] (i₀ ![s.2, s.1])]
  · linarith [hlow ![s.2, s.1]]
  · -- other eigenvectors
    obtain ⟨x, hx, rfl⟩ := exists_torusDualitySum_eq hφ
    have hsum : torusDualitySum (fun s ↦ twistedDualHamiltonian s κ b (x s) - μ • x s) = 0 := by
      simp only [torusDualitySum_apply, map_sum, map_sub, map_smul, ← hH] at hμ ⊢
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hμ, sub_self]
    have hzero := torusDualitySum_eq_zero (fun s ↦ Submodule.sub_mem _
      (twistedDualHamiltonian_mem_dualConstraint s κ b (hx s))
      (Submodule.smul_mem _ μ (hx s))) hsum
    have heig : ∀ s, twistedDualHamiltonian s κ b (x s) = μ • x s := fun s ↦
      sub_eq_zero.1 (congrFun hzero s)
    obtain ⟨s₀, hs₀⟩ : ∃ s, x s ≠ 0 := by
      by_contra! h1
      exact hφ0 (by rw [show x = 0 from funext h1, map_zero])
    obtain ⟨i, hi, -⟩ := eq_smul_sectorState s₀ hs₀ (heig s₀)
    refine ⟨_, hi, by linarith [hle ![s₀.2, s₀.1] i], fun hlt' ↦ ?_⟩
    rw [torusDualitySum_apply]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    by_cases hs : x s = 0
    · rw [hs, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨i', hi', h2⟩ := eq_smul_sectorState s hs (heig s)
      have h3 := hi.symm.trans hi'
      have h4 : -sectorEigenvalue (L := L) κ b ![s₀.2, s₀.1] i - b * L ^ 2 =
          -sectorEigenvalue (L := L) κ b ![s.2, s.1] i' - b * L ^ 2 := by exact_mod_cast h3
      obtain ⟨c, hc⟩ := h2 (i₀ ![s.2, s.1]) fun j hj ↦ by
        linarith [hgap ![s.2, s.1] j hj]
      rw [hc, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- For `c, g > 0` the number `C L e^{-cL}` is less than `g` for all large `L`. -/
theorem eventually_decay_lt (C : ℝ) {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C * L * Real.exp (-(c * L)) < g := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 1 hc).bound
    (c := g / (2 * (|C| + 1))) (by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  obtain ⟨L₀, h3⟩ := eventually_atTop.1 h2
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have h4 := h3 L hL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [pow_one, Real.norm_of_nonneg hL0, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
  have h5 : (L : ℝ) * Real.exp (-(c * L)) ≤ g / (2 * (|C| + 1)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h4
  have h6 : 0 ≤ (L : ℝ) * Real.exp (-(c * L)) := by positivity
  calc C * L * Real.exp (-(c * L)) ≤ |C| * (L * Real.exp (-(c * L))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) h6
    _ ≤ (|C| + 1) * (g / (2 * (|C| + 1))) :=
        mul_le_mul (by linarith) h5 h6 (by positivity)
    _ = g / 2 := by field_simp
    _ < g := by linarith

/-- **Topological order from the finite criterion** at `(a, β)`, for `b = -2β`. -/
theorem hasTopologicalOrder_of_criterion {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : HasTopologicalOrder a (-(2 * β)) := by
  obtain ⟨C, c, g, hc, hg, l₀, hl₀⟩ := exists_low_spectrum ha hβ h
  obtain ⟨l₁, hl₁⟩ := eventually_decay_lt C hc hg
  refine ⟨C, c, g, hc, hg, max l₀ l₁, fun L _ hL ↦ ?_⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (sectorEigenvalue (L := L) a (-(2 * β)) 1)
  refine exists_levels (by linarith) (hl₁ L ((le_max_right _ _).trans hL))
    ⟨⟨i, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi j⟩ ?_
  refine hl₀ L ((le_max_left _ _).trans hL) _ ?_
  have h1 : ∀ J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ, J = torusSign 1 →
      IsGreatest (Set.range (isHermitian_twistedMatrix (l := L) J a (-(2 * β))).eigenvalues)
        (sectorEigenvalue (L := L) a (-(2 * β)) 1 i) := by
    rintro J rfl
    exact ⟨⟨i, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi j⟩
  exact h1 _ torusSign_one.symm

/-- **Topological order in the whole deconfined phase of the `ℤ₂` gauge theory in two dimensions.**
There is one number `l ∈ (0, ∞)` such that

* for every `a < l |β|`: topological order for `a Σ_e (1 - X_e) - 2 |β| Σ_p W_p`, and a bounded
  energy of two static charges;
* for every `a > l |β|`: linear confinement of static charges on large tori. -/
theorem exists_sharp_topologicalOrder : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (a < l * |β| → HasTopologicalOrder a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
      (l * |β| < a → HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_criterion
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨fun h1 ↦ ?_, (h ha hβ).2⟩⟩
  obtain ⟨h2, h3⟩ := (h ha hβ).1 h1
  have h4 := hasTopologicalOrder_of_criterion ha.le hβ h2
  rw [abs_of_neg hβ, mul_neg]
  exact ⟨h4, h3⟩

end LGT.Z2

end
