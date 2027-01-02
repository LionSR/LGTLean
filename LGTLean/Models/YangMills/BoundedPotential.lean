/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.PolynomialScreening
import LGTLean.Models.YangMills.ShortLoopPair

/-!
# Bounded static potential on the physical Hilbert space

Assume a faithful continuous unitary matrix representation with a positive
scalar Casimir and a nonzero polynomial vector in one holonomy. A lattice
with a short loop through every vertex then has a bounded static potential,
at every positive coupling. The bound involves the loop length, the number
of plaquettes through a link and the representation, but neither the volume
nor the separation. Both energies are the lowest spectral points of the
self-adjoint Hamiltonians on the gauge-invariant vectors in Haar `L²`.

This is a finite-lattice result for the Kogut–Susskind Hamiltonian of
arXiv:1503.02312v2, `eq:KS_Ham`, applied to the question of arXiv:1701.06941,
§4.2, lines 1757–1768. No assumption of strong coupling or a mass gap is made.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  {P : Type*} [Fintype P]
variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (hD : Continuous D) (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hT : IsColourBasis T) {g2 : ℝ}
  {plaq : P → Σ x : V, Λ.Path x x}

variable (g2 plaq) in
/-- Uniform bound for all distinct sites of the lattice, with both extrema
realized as the least spectral points on the physical Hilbert spaces. -/
structure HasBoundedPotential (B : ℝ) : Prop where
  /-- Vacuum energy on the full gauge-invariant Haar space. -/
  vacuum : IsGroundEnergy
    (kogutSusskindPhysicalL2 hD μ hT (noMatter V D) (noMatterBasis V) g2 plaq)
    (vacuumGroundEnergy μ hT g2 plaq)
  /-- Pair energy on the full gauge-invariant Haar space with two static charges. -/
  pair : ∀ x y, x ≠ y →
    let E := groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (staticHamiltonian Λ (quarkPair D x y) T g2 plaq)
    E - vacuumGroundEnergy μ hT g2 plaq ∈ Set.Icc 0 B ∧
      IsGroundEnergy
        (kogutSusskindPhysicalL2 hD μ hT (quarkPair D x y) (pairBasis n x y) g2 plaq) E

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem incident_weight_le_of_card (N : ℕ) {M : ℕ} (hg : 0 < g2)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ M) (e : E) :
    ∑ p with e ∈ (plaq p).2.links, 2 * ‖-(1 / (2 * (g2 : ℂ)))‖ * N ≤ M * (N / g2) := by
  have hw : 2 * ‖-(1 / (2 * (g2 : ℂ)))‖ * N = N / g2 := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hg.le]
    field_simp
  rw [Finset.sum_const, nsmul_eq_mul, hw]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard e)) (by positivity)

section Spectrum

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)

include hU hinj in
/-- Identify the variational energy with the spectral infimum, including for
charges in different connected components. -/
theorem isGroundEnergy_static_of_nonempty (hg : 0 < g2)
    (hne : ∃ ψ ∈ (system Λ matter).physical, ψ ≠ 0) :
    IsGroundEnergy (kogutSusskindPhysicalL2 hD μ hT matter bM g2 plaq)
      (groundEnergy Λ matter bM μ (staticHamiltonian Λ matter T g2 plaq)) := by
  rw [staticHamiltonian_eq_couplingHamiltonian]
  exact isGroundEnergy_physicalOperatorL2 hU hinj
    (isGroundEnergy_groundEnergy bM μ matter hU hT (fun _ ↦ half_pos hg) _ plaq
      ((Submodule.ne_bot_iff _).mpr hne))

end Spectrum

variable [Nonempty n] (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D)

include hU hinj in
/-- **Local screening on a lattice with short loops.** If the loops have
length at most `k` and there are at most `M` plaquettes incident to a link,
the stated bound holds for every pair of distinct sites. -/
theorem hasBoundedPotential_of_hasLoopVector {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (hg : 0 < g2)
    {r k : ℕ} (hr : 0 < r)
    (hf : HasLoopVector D r) (hk : Λ.HasShortLoops k)
    {M : ℕ} (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ M) :
    HasBoundedPotential hD μ hT g2 plaq
      (2 * k * (g2 / 2 * (C * r ^ 2) + 2 * (M * (Fintype.card n / g2)))) := by
  constructor
  · rw [vacuumGroundEnergy, ← staticHamiltonian_noMatter Λ hT]
    exact isGroundEnergy_static_of_nonempty hD μ hT _ _ hU hinj hg
      ⟨_, pureVacuum_mem_physical Λ, pureVacuum_ne_zero⟩
  intro x y hxy
  obtain ⟨S, d, h, hS, h0, hd⟩ :=
    exists_hasPairPolynomial_of_shortLoops hD hU hr hf hk x y
  refine ⟨?_, isGroundEnergy_static_of_nonempty hD μ hT _ _ hU hinj hg
    (h.exists_physical_ne_zero μ hD hU hxy)⟩
  have hb := staticPotential_mem_Icc_of_hasPairPolynomial (plaq := plaq)
    (β := (fun _ : P ↦ -(1 / (2 * (g2 : ℂ))))) μ hD hU hT hC0 hC (fun _ ↦ half_pos hg) hxy h h0
    (w := fun _ ↦ M * (Fintype.card n / g2)) (fun e _ ↦ incident_weight_le_of_card _ hg hcard e)
  rw [vacuumGroundEnergy, ← staticHamiltonian_noMatter Λ hT,
    staticHamiltonian_eq_couplingHamiltonian, staticHamiltonian_eq_couplingHamiltonian]
  refine ⟨hb.1, hb.2.trans ?_⟩
  let B := g2 / 2 * (C * r ^ 2) + 2 * (M * (Fintype.card n / g2))
  refine le_trans (b := ∑ _e ∈ S, B) (Finset.sum_le_sum fun e _ ↦ ?_) ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hd e)) _) hC0.le)
      (half_pos hg).le) _
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by unfold B; positivity)

end LGT.YangMills
