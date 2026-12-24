/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MassGapSpecialUnitary
import LGTLean.Models.YangMills.MassGapSpectrum
import LGTLean.Models.YangMills.UnitaryStrongCoupling

/-!
# The spectrum of the Kogut–Susskind Hamiltonian at strong coupling on hypercubic lattices

The theorems of `LGTLean/Models/YangMills/StrongCoupling.lean` as statements about the spectrum of
a self-adjoint operator. For a continuous unitary representation `D` of a compact group by `N × N`
matrices, let `H` be the closure of

  `(g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + Tr U_p†)`

in the Hilbert space of the gauge-invariant states (`LGT.YangMills.kogutSusskindOperator`), without
charges or with static charges. The link spaces are not truncated. Let `D` have the link gap `c`,
`c g⁴ ≥ 160 e N (d - 1)` and `δ = (g²/2) c - 16 e N (d - 1)/g² ≥ (4/5) (g²/2) c`. On the hypercubic
torus of side `L ≥ 4` and on the open hypercubic lattice of side `L ≥ 2`, in any dimension `d ≥ 2`:

* **the mass gap**: without charges `H` is self-adjoint, `E₀` is a simple eigenvalue, the least
  point of the spectrum, and every other point of the spectrum is at least `E₀ + 4 δ`
  (`LGT.YangMills.massGap_spectrum_hypercubicTorus`,
  `LGT.YangMills.massGap_spectrum_hypercubicOpen`);
* **confinement**: with a static quark and a static antiquark at the distance `R ≥ 1`, `H` is
  self-adjoint and the least point `E` of its spectrum satisfies
  `E₀ + δ R ≤ E ≤ E₀ + (g²/2) C R`, if `Σ_a T_a T_a = C` and a central element is represented by a
  number `ζ ≠ 1` (`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus`,
  `LGT.YangMills.strongCoupling_spectrum_hypercubicOpen`).

Every compact connected group has a link gap (`LGT.RepFunctions.exists_hasLinkGap`). For `SU(N)`,
`c = C = (N² - 1)/(2N)`, and for `U(N)`, `c = C = N/2`; these cases are stated with their
constants. `E₀` is `LGT.YangMills.groundEnergy`, the infimum of the energies of the gauge-invariant
states without charges. The constants do not depend on `L`.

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
theorem massGap_spectrum_of_girth_eq_four (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c)
    (h4 : Λ.girth = 4) {plaq : P → Σ x : V, Λ.Path x x} (hlen : ∀ p, (plaq p).2.length ≤ 4) {m : ℕ}
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * m) {g2 : ℝ}
    (hg : 0 < g2) (hstrong : 160 * Real.exp 1 * Fintype.card n * m ≤ c * g2 ^ 2) :
    IsGappedOperator (kogutSusskindOperator hD μ hT (noMatter V D) (noMatterBasis V) g2 plaq)
      (groundEnergy Λ (noMatter V D) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq))
      (4 * excitedLinkEnergy (Fintype.card n) c g2 m) := by
  have hs := isStrongCoupling_of_length_le_four Λ (Fintype.card n) hc.pos hlen hcard hg hstrong
  have h := massGap_spectrum μ hD hU hT hc hs (by omega)
  rwa [linkGap_eq_excitedLinkEnergy, h4, Nat.cast_ofNat, mul_comm _ (4 : ℝ),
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

/-! ### Hypercubic lattices -/

section Hypercubic

variable {L d : ℕ} (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) (hd : 2 ≤ d) {g2 : ℝ}
  (hg : 0 < g2) (hstrong : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) ≤ c * g2 ^ 2)

include hU hc hd hg hstrong

/-- **The mass gap in the spectrum on the hypercubic torus** of any dimension `d ≥ 2` and any side
`L ≥ 4`, for a compact gauge group with the link gap `c`. Let `c g⁴ ≥ 160 e N (d - 1)` and
`δ = (g²/2) c - 16 e N (d - 1)/g²`. The self-adjoint Kogut–Susskind Hamiltonian on the
gauge-invariant states has the simple lowest eigenvalue `E₀`, and the rest of its spectrum lies in
`[E₀ + 4 δ, ∞)`. The lattice spacing is fixed; this is not a statement about the continuum
theory. -/
theorem massGap_spectrum_hypercubicTorus [NeZero L] (hL : 4 ≤ L) :
    IsGappedOperator
      (kogutSusskindOperator hD μ hT (noMatter _ D) (noMatterBasis _) g2 (hypercubicSquares L d))
      (groundEnergy (hypercubicTorus L d) (noMatter _ D) (noMatterBasis _) μ
        (hamiltonian _ hT g2 (hypercubicSquares L d)))
      (4 * excitedLinkEnergy (Fintype.card n) c g2 (d - 1)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact massGap_spectrum_of_girth_eq_four hD hU μ hT hc (girth_hypercubicTorus hL hd)
    (fun p ↦ by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])
    card_filter_mem_links_hypercubicSquares_le hg hstrong

/-- **The mass gap in the spectrum on the open hypercubic lattice** `{0, …, L - 1}^d` with `L ≥ 2`,
`d ≥ 2`: the statement and the constants of `LGT.YangMills.massGap_spectrum_hypercubicTorus`. -/
theorem massGap_spectrum_hypercubicOpen (hL : 2 ≤ L) :
    IsGappedOperator
      (kogutSusskindOperator hD μ hT (noMatter _ D) (noMatterBasis _) g2
        (hypercubicOpenSquares L d))
      (groundEnergy (hypercubicOpen L d) (noMatter _ D) (noMatterBasis _) μ
        (hamiltonian _ hT g2 (hypercubicOpenSquares L d)))
      (4 * excitedLinkEnergy (Fintype.card n) c g2 (d - 1)) :=
  massGap_spectrum_of_girth_eq_four hD hU μ hT hc (girth_hypercubicOpen hL hd)
    (fun p ↦ by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])
    card_filter_mem_links_hypercubicOpenSquares_le hg hstrong

variable [Nonempty n] {C : ℝ} (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {z : G}
  (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1)

include hC hz hζ hzζ

/-- **Mass gap and confinement in the spectrum on the hypercubic torus** of any dimension `d ≥ 2`
and any side `L ≥ 4`, for a compact gauge group with the link gap `c`, the Casimir number `C`, and a
central element that is represented by a number `ζ ≠ 1`. With `c g⁴ ≥ 160 e N (d - 1)`,
`δ = (g²/2) c - 16 e N (d - 1)/g² ≥ (4/5) (g²/2) c` and `E₀` the ground-state energy without
charges, the self-adjoint Kogut–Susskind Hamiltonian on the gauge-invariant states has the simple
lowest eigenvalue `E₀` with the gap `4 δ`; and with a static quark and a static antiquark at the
distance `R`, the least point of its spectrum lies between `E₀ + δ R` and `E₀ + (g²/2) C R`. The
lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem strongCoupling_spectrum_hypercubicTorus [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ D) (noMatterBasis _) μ
      (hamiltonian Λ hT g2 (hypercubicSquares L d))
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      IsGappedOperator (kogutSusskindOperator hD μ hT (noMatter _ D) (noMatterBasis _) g2
        (hypercubicSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length),
          IsGroundEnergy (kogutSusskindOperator hD μ hT (quarkPair D x y) (pairBasis n x y) g2
            (hypercubicSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_hypercubicTorus_of_hasLinkGap hD hU μ hT hc hC hz hζ hzζ hd hg hstrong hL
  exact ⟨h.1, massGap_spectrum_hypercubicTorus hD hU μ hT hc hd hg hstrong hL, fun x y p hxy hp ↦
    ⟨_, h.2.2.2 x y p hxy hp, isGroundEnergy_quarkPair hD hU μ hT hg _ hxy p⟩⟩

/-- **Mass gap and confinement in the spectrum on the open hypercubic lattice** `{0, …, L - 1}^d`
with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus`. -/
theorem strongCoupling_spectrum_hypercubicOpen (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := excitedLinkEnergy (Fintype.card n) c g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ D) (noMatterBasis _) μ
      (hamiltonian Λ hT g2 (hypercubicOpenSquares L d))
    4 / 5 * (g2 / 2 * c) ≤ δ ∧
      IsGappedOperator (kogutSusskindOperator hD μ hT (noMatter _ D) (noMatterBasis _) g2
        (hypercubicOpenSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * C * p.length),
          IsGroundEnergy (kogutSusskindOperator hD μ hT (quarkPair D x y) (pairBasis n x y) g2
            (hypercubicOpenSquares L d)) E := by
  intro Λ δ E₀
  have h := strongCoupling_hypercubicOpen_of_hasLinkGap hD hU μ hT hc hC hz hζ hzζ hd hg hstrong hL
  exact ⟨h.1, massGap_spectrum_hypercubicOpen hD hU μ hT hc hd hg hstrong hL, fun x y p hxy hp ↦
    ⟨_, h.2.2.2 x y p hxy hp, isGroundEnergy_quarkPair hD hU μ hT hg _ hxy p⟩⟩

end Hypercubic

/-! ### The special unitary groups -/

section SpecialUnitary

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  [ν.IsOpenPosMeasure] [Nontrivial n] {S : ι → lieAlgebra (specialUnitaryHom n)}
  (hS : IsColourBasis S) {L d : ℕ} (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
  (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) ≤
    ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2)

include hd hg hstrong

/-- **Mass gap and confinement of `SU(N)` in the spectrum on the hypercubic torus**, `N ≥ 2`, of any
dimension `d ≥ 2` and any side `L ≥ 4`. Let `g⁴ ≥ 320 e N² (d - 1)/(N² - 1)` and
`δ = (g²/2) C_F - 16 e N (d - 1)/g² ≥ (4/5) (g²/2) C_F` with `C_F = (N² - 1)/(2N)`. The self-adjoint
Kogut–Susskind Hamiltonian on the gauge-invariant states has the simple lowest eigenvalue `E₀`, and
the rest of its spectrum lies in `[E₀ + 4 δ, ∞)`; with a static quark and a static antiquark at the
distance `R`, the least point of its spectrum lies between `E₀ + δ R` and `E₀ + (g²/2) C_F R`. The
lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem strongCoupling_spectrum_hypercubicTorus_specialUnitary [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := stringGap n g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ (specialUnitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicSquares L d))
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      IsGappedOperator (kogutSusskindOperator continuous_specialUnitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length),
          IsGroundEnergy (kogutSusskindOperator continuous_specialUnitaryHom ν hS (quarkPair _ x y)
            (pairBasis n x y) g2 (hypercubicSquares L d)) E := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact strongCoupling_spectrum_hypercubicTorus continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup ν hS (hasLinkGap_specialUnitary hS) hd hg
    ((strongCoupling_iff_specialUnitary n g2 (d - 1)).1 hstrong)
    hS.sum_mul_self_eq_fundamentalCasimir hz hζ hzζ hL

/-- **Mass gap and confinement of `SU(N)` in the spectrum on the open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus_specialUnitary`. -/
theorem strongCoupling_spectrum_hypercubicOpen_specialUnitary (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := stringGap n g2 (d - 1)
    let E₀ := groundEnergy Λ (noMatter _ (specialUnitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicOpenSquares L d))
    4 / 5 * (g2 / 2 * fundamentalCasimir n) ≤ δ ∧
      IsGappedOperator (kogutSusskindOperator continuous_specialUnitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicOpenSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 / 2 * fundamentalCasimir n * p.length),
          IsGroundEnergy (kogutSusskindOperator continuous_specialUnitaryHom ν hS (quarkPair _ x y)
            (pairBasis n x y) g2 (hypercubicOpenSquares L d)) E := by
  obtain ⟨z, hz, ζ, hζ, -, hzζ⟩ := exists_mem_center_specialUnitaryGroup n
  exact strongCoupling_spectrum_hypercubicOpen continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup ν hS (hasLinkGap_specialUnitary hS) hd hg
    ((strongCoupling_iff_specialUnitary n g2 (d - 1)).1 hstrong)
    hS.sum_mul_self_eq_fundamentalCasimir hz hζ hzζ hL

end SpecialUnitary

/-! ### The unitary groups -/

section Unitary

variable [MeasurableSpace (unitaryGroup n ℂ)] [BorelSpace (unitaryGroup n ℂ)]
  (ν : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  [ν.IsOpenPosMeasure] [Nonempty n] {S : ι → lieAlgebra (unitaryHom n)}
  (hS : IsColourBasis S) {L d : ℕ} (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
  (hstrong : 320 * Real.exp 1 * (d - 1 : ℕ) ≤ g2 ^ 2)

include hd hg hstrong

/-- **Mass gap and confinement of `U(N)` in the spectrum on the hypercubic torus**, `N ≥ 1`, of any
dimension `d ≥ 2` and any side `L ≥ 4`. Let `g⁴ ≥ 320 e (d - 1)` and
`δ = N (g²/4 - 16 e (d - 1)/g²) ≥ N g²/5`. The self-adjoint Kogut–Susskind Hamiltonian on the
gauge-invariant states has the simple lowest eigenvalue `E₀`, and the rest of its spectrum lies in
`[E₀ + 4 δ, ∞)`; with a static quark and a static antiquark at the distance `R`, the least point of
its spectrum lies between `E₀ + δ R` and `E₀ + (g² N/4) R`. The lattice spacing is fixed; this is
not a statement about the continuum theory. -/
theorem strongCoupling_spectrum_hypercubicTorus_unitary [NeZero L] (hL : 4 ≤ L) :
    let Λ := hypercubicTorus L d
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2)
    let E₀ := groundEnergy Λ (noMatter _ (unitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicSquares L d))
    g2 * Fintype.card n / 5 ≤ δ ∧
      IsGappedOperator (kogutSusskindOperator continuous_unitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 * Fintype.card n / 4 * p.length),
          IsGroundEnergy (kogutSusskindOperator continuous_unitaryHom ν hS (quarkPair _ x y)
            (pairBasis n x y) g2 (hypercubicSquares L d)) E := by
  have h := strongCoupling_spectrum_hypercubicTorus continuous_unitaryHom
    unitaryHom_mem_unitaryGroup ν hS (hasLinkGap_unitary hS) hd hg
    (strongCoupling_unitary _ hstrong) hS.sum_mul_self_eq_card_div_two
    neg_one_mem_center_unitaryGroup (by norm_num) unitaryHom_neg_one hL
  rwa [excitedLinkEnergy_unitary,
    show 4 / 5 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n / 5 by ring,
    show g2 / 2 * ((Fintype.card n : ℝ) / 2) = g2 * Fintype.card n / 4 by ring] at h

/-- **Mass gap and confinement of `U(N)` in the spectrum on the open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_spectrum_hypercubicTorus_unitary`. -/
theorem strongCoupling_spectrum_hypercubicOpen_unitary (hL : 2 ≤ L) :
    let Λ := hypercubicOpen L d
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2)
    let E₀ := groundEnergy Λ (noMatter _ (unitaryHom n)) (noMatterBasis _) ν
      (hamiltonian Λ hS g2 (hypercubicOpenSquares L d))
    g2 * Fintype.card n / 5 ≤ δ ∧
      IsGappedOperator (kogutSusskindOperator continuous_unitaryHom ν hS (noMatter _ _)
        (noMatterBasis _) g2 (hypercubicOpenSquares L d)) E₀ (4 * δ) ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        ∃ E ∈ Set.Icc (E₀ + δ * p.length) (E₀ + g2 * Fintype.card n / 4 * p.length),
          IsGroundEnergy (kogutSusskindOperator continuous_unitaryHom ν hS (quarkPair _ x y)
            (pairBasis n x y) g2 (hypercubicOpenSquares L d)) E := by
  have h := strongCoupling_spectrum_hypercubicOpen continuous_unitaryHom
    unitaryHom_mem_unitaryGroup ν hS (hasLinkGap_unitary hS) hd hg
    (strongCoupling_unitary _ hstrong) hS.sum_mul_self_eq_card_div_two
    neg_one_mem_center_unitaryGroup (by norm_num) unitaryHom_neg_one hL
  rwa [excitedLinkEnergy_unitary,
    show 4 / 5 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n / 5 by ring,
    show g2 / 2 * ((Fintype.card n : ℝ) / 2) = g2 * Fintype.card n / 4 by ring] at h

end Unitary

end YangMills

end LGT

end
