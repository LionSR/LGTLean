/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ElectricGap
import LGTLean.Realization.SpecialUnitaryGap

/-!
# The gap of pure `SU(N)` lattice gauge theory in the strong-coupling limit

The strong-coupling Hamiltonian of the pure `SU(N)` gauge theory is the electric energy
`H_E = (g²/2) Σ_e E_e²`. On the untruncated link space of all representative functions, for
`g² > 0`, `N ≥ 2` and on any finite lattice, this file proves, with `C_F = (N² - 1)/(2N)`:

* the state without flux is the unique state without energy
  (`LGT.YangMills.electric_eq_zero_iff_specialUnitary`);
* every other energy of a gauge-invariant state is at least `(g²/2) C_F` times the length of a
  shortest cycle of the lattice, and the Wilson loop of a shortest cycle on the vacuum attains it
  (`LGT.YangMills.isLeast_strongCoupling_gap_girth`);
* hence on the square torus and on the hypercubic torus with `L ≥ 4`, and on the open hypercubic
  lattice, in every dimension `d ≥ 2`, **the gap is `4 (g²/2) C_F = g² (N² - 1)/N`**, the energy of
  the plaquette `Tr U_p |Ω⟩`, uniformly in the volume
  (`LGT.YangMills.isLeast_strongCoupling_gap_hypercubicTorus`,
  `LGT.YangMills.isLeast_strongCoupling_gap_hypercubicOpen`);
* as an inequality of quadratic forms, `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) C_F girth(Λ) (‖Ψ‖² - |⟨Ω, Ψ⟩|²)` for all
  gauge-invariant `Ψ` (`LGT.YangMills.girth_mul_le_latticeInner_electric`).

For `N = 2` the values are those of `LGTLean/Models/SU2Lattice/StrongCouplingGap.lean`, which uses
the representation basis of `SU(2)`. Here no representation theory beyond the least Casimir of
`sl_N` enters (`LGTLean/Realization/SpecialUnitaryGap.lean`). The results are instances of those of
`LGTLean/Models/YangMills/ElectricGap.lean` for a compact group with a link gap.

**Scope restriction (finite lattice, electric Hamiltonian alone):** the source works on the infinite
lattice `ℤ^d`, and the gap is that of `H_E`, the limit `g² → ∞` at a fixed lattice spacing; it is
not a statement about the continuum limit. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1137; Kogut and Susskind,
Phys. Rev. D 11 (1975) 395.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype E] (Λ : Lattice V E) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The excited energies of the pure `SU(N)` theory at strong coupling**: every eigenvalue of
`H_E` with a gauge-invariant eigenvector is real, and is zero or at least `(g²/2) (N² - 1)/(2N)`
times the length of a shortest cycle of the lattice. Source: arXiv:1503.02312v2,
lines 1095–1137. -/
theorem strongCoupling_gap_girth [Fintype V] (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))}
    (hΨ : Ψ ∈ (system Λ (noMatter V (specialUnitaryHom n))).physical) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : (system Λ (noMatter V (specialUnitaryHom n))).electric
      (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ (t = 0 ∨ g2 / 2 * fundamentalCasimir n * Λ.girth ≤ t) := by
  obtain ⟨c, hle, hc⟩ := exists_hasLinkGap_specialUnitary hT
  obtain ⟨t, ht, h'⟩ := electricGap_girth Λ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hc hg hΨ hne h
  refine ⟨t, ht, h'.imp_right fun h ↦ le_trans ?_ h⟩
  gcongr

/-- **The vacuum is the unique state without electric energy**, for `g² > 0`, among all states of
the pure theory. Source: arXiv:1503.02312v2, lines 1095–1104. -/
theorem electric_eq_zero_iff_specialUnitary [Finite V] (hT : IsColourBasis T) {g2 : ℝ}
    (hg : 0 < g2) {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))} :
    (system Λ (noMatter V (specialUnitaryHom n))).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = 0 ↔
      ∃ a : ℂ, Ψ = a • pureVacuum (specialUnitaryHom n) V E := by
  obtain ⟨c, -, hc⟩ := exists_hasLinkGap_specialUnitary hT
  exact electric_eq_zero_iff Λ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT hc
    hg

/-- **The gap of pure `SU(N)` lattice gauge theory at strong coupling**, on any finite lattice with
a cycle, for `N ≥ 2`: the least nonzero eigenvalue of `H_E` on the gauge-invariant states is
`(g²/2) (N² - 1)/(2N)` times the length of a shortest cycle, and it is attained by the Wilson loop
of such a cycle on the vacuum. Source: arXiv:1503.02312v2, lines 1095–1137. -/
theorem isLeast_strongCoupling_gap_girth [Fintype V] [Nontrivial n] (hT : IsColourBasis T) {g2 : ℝ}
    (hg : 0 < g2) {x : V} (p : Λ.Path x x) (h0 : 0 < p.length) (hp : p.links.card = p.length)
    (hgirth : p.length = Λ.girth) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (system Λ (noMatter V (specialUnitaryHom n))).physical, Ψ ≠ 0 ∧
        (system Λ (noMatter V (specialUnitaryHom n))).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 / 2 * fundamentalCasimir n * Λ.girth) :=
  isLeast_electricGap_girth Λ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hg p h0 hp hgirth

/-- The gap on a lattice whose shortest cycles have four links. -/
theorem isLeast_strongCoupling_gap_of_girth_eq_four [Fintype V] [Nontrivial n]
    (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 < g2) (h4 : Λ.girth = 4) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (system Λ (noMatter V (specialUnitaryHom n))).physical, Ψ ≠ 0 ∧
        (system Λ (noMatter V (specialUnitaryHom n))).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * fundamentalCasimir n)) :=
  isLeast_electricGap_of_girth_eq_four Λ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hg h4

/-- **The gap on the square torus** with `L ≥ 4` is the energy `4 (g²/2) (N² - 1)/(2N)` of a
plaquette. -/
theorem isLeast_strongCoupling_gap_squareTorus [Nontrivial n] (hT : IsColourBasis T) {L : ℕ}
    [NeZero L] (hL : 4 ≤ L) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (squareTorus L) (noMatter _ (specialUnitaryHom n))).physical, Ψ ≠ 0 ∧
          (system (squareTorus L) (noMatter _ (specialUnitaryHom n))).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * fundamentalCasimir n)) :=
  isLeast_electricGap_squareTorus continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hL hg

/-- **The gap on the hypercubic torus** of any dimension `d ≥ 2` with `L ≥ 4` is the energy
`4 (g²/2) (N² - 1)/(2N)` of a plaquette, uniformly in the volume. -/
theorem isLeast_strongCoupling_gap_hypercubicTorus [Nontrivial n] (hT : IsColourBasis T)
    {L d : ℕ} [NeZero L] (hL : 4 ≤ L) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (hypercubicTorus L d) (noMatter _ (specialUnitaryHom n))).physical, Ψ ≠ 0 ∧
          (system (hypercubicTorus L d) (noMatter _ (specialUnitaryHom n))).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * fundamentalCasimir n)) :=
  isLeast_electricGap_hypercubicTorus continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hL hd hg

/-- **The gap on the open hypercubic lattice** of any dimension `d ≥ 2` with `L ≥ 2` is the energy
`4 (g²/2) (N² - 1)/(2N)` of a plaquette, uniformly in the volume. -/
theorem isLeast_strongCoupling_gap_hypercubicOpen [Nontrivial n] (hT : IsColourBasis T)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (hypercubicOpen L d) (noMatter _ (specialUnitaryHom n))).physical, Ψ ≠ 0 ∧
          (system (hypercubicOpen L d) (noMatter _ (specialUnitaryHom n))).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * fundamentalCasimir n)) :=
  isLeast_electricGap_hypercubicOpen continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    hT.sum_mul_self_eq_fundamentalCasimir hL hd hg

/-! ### The gap as an inequality of quadratic forms -/

/-- **The gap at strong coupling as an inequality of quadratic forms**, in the inner product of
`L²(SU(N)^E)` with the normalized Haar measure: for every gauge-invariant state `Ψ` of the pure
theory `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) C_F girth(Λ) (‖Ψ‖² - |⟨Ω, Ψ⟩|²)`. -/
theorem girth_mul_le_latticeInner_electric [Fintype V] [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2)
    {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))}
    (hΨ : Ψ ∈ (system Λ (noMatter V (specialUnitaryHom n))).physical) :
    g2 / 2 * fundamentalCasimir n * Λ.girth *
        ((latticeInner (noMatterBasis V) μ Ψ Ψ).re -
          ‖latticeInner (noMatterBasis V) μ (pureVacuum (specialUnitaryHom n) V E) Ψ‖ ^ 2) ≤
      (latticeInner (noMatterBasis V) μ Ψ ((system Λ (noMatter V (specialUnitaryHom n))).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ)).re := by
  obtain ⟨c, hle, hc⟩ := exists_hasLinkGap_specialUnitary hT
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_)
    (girth_mul_le_latticeInner_electric_of_hasLinkGap Λ μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT hc hg hΨ)
  · gcongr
  · exact sub_nonneg.2 (norm_sq_latticeInner_pureVacuum_le μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup Ψ)

end YangMills

end LGT

end
