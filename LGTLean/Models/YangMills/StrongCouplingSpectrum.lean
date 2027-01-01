/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MassGapSpectrum

/-!
# The spectrum of the Kogut–Susskind Hamiltonian at strong coupling

The theorems of `LGTLean/Models/YangMills/StrongCoupling.lean` as statements about the spectrum of
a self-adjoint operator. For a continuous unitary representation `D` of a compact group by `N × N`
matrices, let `H` be the closure of

  `(g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)`

in the Hilbert space of the gauge-invariant states (`LGT.YangMills.kogutSusskindOperator`), without
charges or with static charges. The link spaces are not truncated.

* **The mass gap** (`LGT.YangMills.massGap_spectrum_of_isSquareLattice`): on a lattice of girth four
  with at most `2 m` plaquettes, of four links, at a link, such as the hypercubic lattices of
  dimension `m + 1`, and for a link gap `c` with `c g⁴ ≥ 160 e N m`, `H` is self-adjoint without
  charges, `E₀` is a simple eigenvalue, the least point of the spectrum, and every other point of
  the spectrum is at least `E₀ + 4 δ` with `δ = (g²/2) c - 16 e N m/g²`.
* **Static charges** (`LGT.YangMills.isGroundEnergy_quarkPair`): with a static quark and a static
  antiquark, at every coupling, `H` is self-adjoint and the least point of its spectrum is the
  infimum of the energies that `LGTLean/Models/YangMills/StrongCoupling.lean` bounds.

`E₀` is `LGT.YangMills.groundEnergy`, the infimum of the energies of the gauge-invariant states
without charges. The constants do not depend on the size of the lattice. Both statements, with the
static potential, are collected in `LGT.YangMills.HasMassGap` and
`LGT.YangMills.HasLinearPotential` (`LGTLean/Models/YangMills/PhysicalHamiltonian.lean`).

The lattice spacing is fixed and the coupling is strong; these are not statements about the
continuum theory.

**Scope restriction (finite lattice):** the source works on the infinite lattice, at order zero in
the magnetic term. See `docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The bounds with the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

section Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P]

/-- **The Kogut–Susskind Hamiltonian as a self-adjoint operator**: the closure of
`(g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)` in the Hilbert space of the gauge-invariant
states, with matter at the vertices. Source: arXiv:1503.02312v2, `eq:KS_Ham`. -/
abbrev kogutSusskindOperator (hT : IsColourBasis T) {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
    [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (g2 : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) :=
  physicalHamiltonian μ hD hT matter bM (fun _ ↦ g2 / 2) (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq

include hU

/-- **The mass gap in the spectrum on a lattice of girth four** whose plaquettes have four links, at
most `2 m` of them at a link, for a compact gauge group with the link gap `c`. For
`160 e N m ≤ c g⁴` and `δ = (g²/2) c - 16 e N m/g²`, the self-adjoint Kogut–Susskind Hamiltonian on
the gauge-invariant states has the simple lowest eigenvalue `E₀`, and the rest of its spectrum lies
in `[E₀ + 4 δ, ∞)`. -/
theorem massGap_spectrum_of_isSquareLattice (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c)
    {plaq : P → Σ x : V, Λ.Path x x} {m : ℕ} (hΛ : IsSquareLattice Λ plaq m) {g2 : ℝ}
    (hg : 0 < g2) (hstrong : 160 * Real.exp 1 * Fintype.card n * m ≤ c * g2 ^ 2) :
    IsGappedOperator (kogutSusskindOperator hD μ hT (noMatter V D) (noMatterBasis V) g2 plaq)
      (groundEnergy Λ (noMatter V D) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq))
      (4 * excitedLinkEnergy (Fintype.card n) c g2 m) := by
  have hs := isStrongCoupling_of_length_le_four Λ (Fintype.card n) hc.pos hΛ.length_le hΛ.card_le hg
    hstrong
  have h := massGap_spectrum μ hD hU hT hc hs (by rw [hΛ.girth_eq]; norm_num)
  rwa [linkGap_eq_excitedLinkEnergy, hΛ.girth_eq, Nat.cast_ofNat, mul_comm _ (4 : ℝ),
    ← minMaxValue_physical_zero_eq_of_hasLinkGap hD hU Λ μ hT hc hs,
    ← groundEnergy_eq_minMaxValue _ _ hD hU, ← staticHamiltonian_eq_couplingHamiltonian,
    staticHamiltonian_noMatter Λ hT] at h

/-- **The spectrum with a static quark and a static antiquark**, at every coupling `g² > 0` and on
every finite lattice with a path from `x` to `y ≠ x`: the Kogut–Susskind Hamiltonian on the
gauge-invariant states is self-adjoint, and the infimum of the energies of the gauge-invariant
algebraic states is the least point of its spectrum. -/
theorem isGroundEnergy_quarkPair [Nonempty n] (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 < g2)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    IsGroundEnergy (kogutSusskindOperator hD μ hT (quarkPair D x y) (pairBasis n x y) g2 plaq)
      (groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
        (staticHamiltonian Λ (quarkPair D x y) T g2 plaq)) := by
  rw [staticHamiltonian_eq_couplingHamiltonian]
  refine isGroundEnergy_groundEnergy _ μ _ hU hT (fun _ ↦ half_pos hg) _ plaq fun h ↦ ?_
  refine pairState_pureVacuum_ne_zero Λ hD hU hxy p ?_
  have h1 := pairState_mem_physical Λ hxy p (pureVacuum_mem_physical (D := D) Λ)
  rwa [h, Submodule.mem_bot] at h1

end Lattice

end YangMills

end LGT

end
