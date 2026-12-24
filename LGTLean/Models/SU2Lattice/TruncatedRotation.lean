/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CompactGroupFermion.Rotation
import LGTLean.Models.SU2Lattice.TruncatedFermions

/-!
# One transformation after every step for `SU(2)` with fermions and a cutoff of the spin

The Hamiltonian of `SU(2)` lattice gauge theory with a doublet of fermions on the hypercubic torus
`(ℤ/L)^d`, with the spins `j ≤ N/2` on the links, and local terms `W_j` that break the gauge
invariance, are simulated by steps `e^{-ix(H₀ + Σ_j W_j)}`. After every step acts
`R = Π_v (P_v + e^{-2πi a_v / M} (1 - P_v))`, `M = 2^{(2 R₀ - 1)^d}`, where `P_v` is the projection
onto the states that are invariant under all transformations of `SU(2)` at `v`. Then all `P_v` are
conserved for a time that is exponential in `R₀`, uniformly in `L`
(`LGT.SU2Lattice.exists_truncated_rotation_protection_hypercubic`). This protects the full Gauss law
of the nonabelian group, not only a component.

The electric energy enters through its largest value `g² N (N + 2) / 8` on a link, so the length of
the step tends to zero as the cutoff `N` tends to infinity.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`, line 699. Source of the scheme for
`U(1)`: arXiv:2006.16248 (`main-arxiv.tex`), lines 722–852. The statement is not in the sources.
-/

open ManyBody Matrix Finset MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace SU2Lattice

open SU2Irreps Untruncated GaugeSystem PeriodicAverage FiniteGroupFermion

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {L d : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] (N : ℕ) (g2 : ℝ≥0)
  (m : (Fin d → ZMod L) → ℝ) (lamB : ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ)

/-- The equality of the configurations is decided on the links and on the vertices. -/
local instance : DecidableEq (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
    ((Fin d → ZMod L) → Finset (Fin 2))) :=
  instDecidableEqProd

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  (hDc : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ)

set_option quotPrecheck false in
/-- The projection `P_v` onto the states that are invariant under the gauge transformations at
`v`. -/
local notation "𝖯" => (truncatedSystem hD (hypercubicTorus L d) N).haarGaussProjector ν

/-- **The Gauss law of `SU(2)` with fermions and spins `j ≤ N/2` is protected for an exponentially
long time by one unitary after every step**, on the hypercubic torus: for every `R₀ ≥ 1` there are
integers `1 ≤ a_v ≤ 2^{(2 R₀ - 1)^d - 1}` such that, with `M = 2^{(2 R₀ - 1)^d}` and
`R = Π_v e^{-(2πi / M) a_v (1 - P_v)}`, for `ln 2 / 2 ≤ κ' < κ₀` and steps `x` with
`κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (M x)`, `λ₁ = 60 π e^{-κ'} J₀ / (κ₀ - κ')`, the circuit
`𝒞 = R e^{-ix(H₀ + Σ_j W_j)}` satisfies
`‖𝒞^{-k} P_v 𝒞^k - P_v‖ ≤ 2 ((M x λ₁ / 2 π) e^{κ₀ - κ'} + 10 k x J₀ e^{-κ' (R₀ + 1)})`
at every vertex and for every number `k` of steps. Here `J₀` is
`2 d e^{2 κ₀} (g² N (N + 2) / 8 + 4 t₀) + 2 e^{κ₀} μ + 8 d (d - 1) e^{4 κ₀} |λ_B| + b e^{r κ₀} δ`,
which does not depend on `L`. -/
theorem exists_truncated_rotation_protection_hypercubic {J : Type*} [Fintype J]
    {T : J → Finset (Fin d → ZMod L)}
    {W : J → Matrix (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
      ((Fin d → ZMod L) → Finset (Fin 2))) (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
      ((Fin d → ZMod L) → Finset (Fin 2))) ℂ}
    (hW : ∀ j, IsSelfAdjoint (W j)) {b r : ℕ} {μ t₀ δ : ℝ≥0}
    (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
    (hμ : ∀ v, |m v| ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
    (hWT : ∀ j, W j ∈ (truncatedNet hD N ν hDc hU).region (T j))
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ a : (Fin d → ZMod L) → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ 2 ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' x J₀ : ℝ}, J₀ = couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 2
          (g2 * (N * (N + 2)) / 8) (2 * μ) ‖lamB‖₊ t₀ δ κ₀ →
        0 < x → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale J₀ κ₀ κ' ≤
          2 * Real.pi / ((2 ^ (2 * R - 1) ^ d : ℕ) * x) →
        ∀ (v : Fin d → ZMod L) (k : ℕ),
        letI 𝒞 := chargeUnitary (fun v ↦ 1 - 𝖯 v) a (2 ^ (2 * R - 1) ^ d) univ *
          exp ((-x) • (Complex.I • ((truncatedModel hD N g2 m lamB t).fermionicHamiltonian
            (fun _ ↦ parity) + ∑ j, W j)))
        ‖star (𝒞 ^ k) * 𝖯 v * 𝒞 ^ k - 𝖯 v‖ ≤
          2 * (energyScale J₀ κ₀ κ' / (2 * Real.pi / ((2 ^ (2 * R - 1) ^ d : ℕ) * x)) *
              Real.exp (κ₀ - κ') +
            10 * (k * x) * J₀ * Real.exp (-(κ' * (R + 1)))) := by
  have h := (isUnitaryFermionSystem_truncatedSystem hD (hypercubicTorus L d) hU
    N).exists_rotation_protection_hypercubic (μ := 2 * μ) ν
    (isContinuousAction_truncatedSystem hD (hypercubicTorus L d) hDc N)
    (helec := fun _ ↦ diagEnd_mem_truncatedLink_invariants hD N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (hmass := fun _ ↦ Subalgebra.smul_mem _ (FermionFock.number_mem_basisMatter_invariants D 1) _)
    (isSelfAdjoint_truncatedElectric hD (hypercubicTorus L d) N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun v ↦ isSelfAdjoint_truncatedMass hD (hypercubicTorus L d) N (m v) v) hW lamB hb hr
    (norm_truncatedModel_electric_le hD L d N g2) (norm_truncatedModel_mass_le hD N m hμ) ht hδ
    (fun v ↦ by
      change diagEnd _ * _ = _ * diagEnd _
      rw [mul_smul_comm, smul_mul_assoc, diagEnd_mul, diagEnd_mul]
      simp only [mul_comm]) hWT hΓT hR
  simp only [Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_ofNat] at h
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun {κ₀ κ' x J₀} hJ₀ ↦ ?_⟩
  subst hJ₀
  exact h

end SU2Lattice

end LGT
