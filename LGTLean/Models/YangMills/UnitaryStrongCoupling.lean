/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StrongCoupling
import LGTLean.Realization.UnitaryGap

/-!
# Mass gap and confinement of `U(N)` lattice gauge theory at strong coupling

For `U(N)`, `N ≥ 1`, with link spaces that are not truncated, the gap of the electric energy of a
link and the Casimir number of the defining representation are both `N/2`
(`LGTLean/Realization/UnitaryGap.lean`), and the centre `U(1)` acts by numbers. So the general
theorems of `LGTLean/Models/YangMills/` apply, on finite lattices:

* without the magnetic term, the least nonzero eigenvalue of `H_E = (g²/2) Σ_e E_e²` on the
  gauge-invariant states is `4 (g²/2)(N/2) = g² N` on the hypercubic torus of side `L ≥ 4` and on
  the open hypercubic lattice of side `L ≥ 2`, in every dimension `d ≥ 2`
  (`LGT.YangMills.isLeast_electricGap_hypercubicTorus_unitary`,
  `LGT.YangMills.isLeast_electricGap_hypercubicOpen_unitary`), and the least energy of a static
  quark and a static antiquark at a distance `R` is `(g²/2)(N/2) R`
  (`LGT.YangMills.isLeast_electric_quarkPair_unitary`);
* at every coupling the static potential is at most `(g²/2)(N/2) R` above the vacuum
  (`LGT.YangMills.groundEnergy_quarkPair_le_unitary`);
* with the magnetic term and `g⁴ ≥ 320 e (d - 1)`, a condition that does not depend on `N`, there is
  a mass gap of at least `4 δ` and the static potential is at least `δ R`, with
  `δ = N (g²/4 - 16 e (d - 1)/g²) ≥ N g²/5`
  (`LGT.YangMills.strongCoupling_hypercubicTorus_unitary`,
  `LGT.YangMills.strongCoupling_hypercubicOpen_unitary`).

For `N = 1` this is compact `U(1)` theory. The generator is `1/√2`, so that `g²` is twice the
coupling of the convention in which `E` is the integer flux. In three dimensions of space (`d = 3`)
compact `U(1)` theory is expected to have a phase with a massless photon at weak coupling, which the
condition on `g²` excludes.

The lattice spacing is fixed and the coupling is strong; these are not statements about the
continuum theory.

**Scope restriction (finite lattice, min–max values):** as in
`LGTLean/Models/YangMills/StrongCoupling.lean`; see
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`. The strong-coupling picture of the
source, arXiv:1503.02312v2, lines 1095–1157, is of order zero in the magnetic term; the bounds with
the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (unitaryHom n)}

/-- The Casimir number of the defining representation of `U(N)`, as a real number. -/
theorem _root_.LGT.RepFunctions.IsColourBasis.sum_mul_self_eq_card_div_two (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = (((Fintype.card n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [hT.sum_mul_self_unitary]
  push_cast
  rfl

/-- **The centre of `U(N)`** contains `-1`. -/
theorem neg_one_mem_center_unitaryGroup :
    (-1 : unitaryGroup n ℂ) ∈ Subgroup.center (unitaryGroup n ℂ) :=
  Subgroup.mem_center_iff.2 fun g ↦ by rw [mul_neg, neg_mul, mul_one, one_mul]

theorem unitaryHom_neg_one : unitaryHom n (-1) = (-1 : ℂ) • 1 := by
  rw [neg_smul, one_smul]
  rfl

/-! ### The electric energy alone -/

section Electric

variable [Nonempty n] (hT : IsColourBasis T) {L d : ℕ} (hd : 2 ≤ d) {g2 : ℝ}

include hT hd

/-- **The gap of the electric energy of `U(N)` theory on the hypercubic torus** of any dimension
`d ≥ 2` with `L ≥ 4` is `g² N`, uniformly in the volume. -/
theorem isLeast_electricGap_hypercubicTorus_unitary [NeZero L] (hL : 4 ≤ L) (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (hypercubicTorus L d) (noMatter _ (unitaryHom n))).physical, Ψ ≠ 0 ∧
          (system (hypercubicTorus L d) (noMatter _ (unitaryHom n))).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 * Fintype.card n) := by
  have h := isLeast_electricGap_hypercubicTorus continuous_unitaryHom unitaryHom_mem_unitaryGroup hT
    (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two hL hd hg
  rwa [show 4 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n by ring] at h

/-- **The gap of the electric energy of `U(N)` theory on the open hypercubic lattice** of any
dimension `d ≥ 2` with `L ≥ 2` is `g² N`, uniformly in the volume. -/
theorem isLeast_electricGap_hypercubicOpen_unitary (hL : 2 ≤ L) (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (hypercubicOpen L d) (noMatter _ (unitaryHom n))).physical, Ψ ≠ 0 ∧
          (system (hypercubicOpen L d) (noMatter _ (unitaryHom n))).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 * Fintype.card n) := by
  have h := isLeast_electricGap_hypercubicOpen continuous_unitaryHom unitaryHom_mem_unitaryGroup hT
    (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two hL hd hg
  rwa [show 4 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n by ring] at h

end Electric

section Static

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  [Nonempty n]

/-- **The static potential of `U(N)` without the magnetic term is linear**: the least energy of a
static quark at `x` and a static antiquark at `y ≠ x` is `(g²/2)(N/2)` times the length of a
shortest path. Source: arXiv:1503.02312v2, lines 1127–1157. -/
theorem isLeast_electric_quarkPair_unitary (hT : IsColourBasis T) {g2 : ℝ} (hg : 0 ≤ g2) {x y : V}
    (hxy : x ≠ y) (p : Λ.Path x y) (hp : ∀ q : Λ.Path x y, p.length ≤ q.length) :
    IsLeast {t : ℝ | ∃ Ψ ∈ (system Λ (quarkPair (unitaryHom n) x y)).physical, Ψ ≠ 0 ∧
        (system Λ (quarkPair (unitaryHom n) x y)).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 / 2 * ((Fintype.card n : ℝ) / 2) * p.length) :=
  isLeast_electric_quarkPair_of_hasLinkGap Λ continuous_unitaryHom unitaryHom_mem_unitaryGroup hT
    (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two neg_one_mem_center_unitaryGroup
    (by norm_num) (neg_ne_zero.2 one_ne_zero) unitaryHom_neg_one hg hxy p hp

/-- **The static potential of `U(N)` is at most linear at every coupling** `g² > 0`:
`E(x, y) ≤ E₀ + (g²/2)(N/2) |p|` for a path `p` from `x` to `y ≠ x` that follows no link twice, on
every finite lattice with any set of plaquettes. -/
theorem groundEnergy_quarkPair_le_unitary [MeasurableSpace (unitaryGroup n ℂ)]
    [BorelSpace (unitaryGroup n ℂ)] (μ : Measure (unitaryGroup n ℂ)) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {P : Type*} [Fintype P] (hT : IsColourBasis T)
    {g2 : ℝ} (hg : 0 < g2) (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    groundEnergy Λ (quarkPair (unitaryHom n) x y) (pairBasis n x y) μ
        (staticHamiltonian Λ (quarkPair (unitaryHom n) x y) T g2 plaq) ≤
      groundEnergy Λ (noMatter V (unitaryHom n)) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq) +
        g2 / 2 * ((Fintype.card n : ℝ) / 2) * p.length :=
  groundEnergy_quarkPair_le_of_sum_mul_self Λ continuous_unitaryHom unitaryHom_mem_unitaryGroup μ hT
    hT.sum_mul_self_eq_card_div_two hg plaq hxy p hp

end Static

/-! ### Strong coupling with the magnetic term -/

section Hypercubic

variable [MeasurableSpace (unitaryGroup n ℂ)] [BorelSpace (unitaryGroup n ℂ)]
  (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] [Nonempty n]

/-- `(g²/2) c - 16 e N m/g² = N (g²/4 - 16 e m/g²)` for `c = N/2`. -/
theorem excitedLinkEnergy_unitary (N : ℕ) (g2 : ℝ) (m : ℕ) :
    excitedLinkEnergy N ((N : ℝ) / 2) g2 m = N * (g2 / 4 - 16 * Real.exp 1 * m / g2) := by
  rw [excitedLinkEnergy]
  ring

theorem strongCoupling_unitary (N : ℕ) {g2 : ℝ} {m : ℕ} (h : 320 * Real.exp 1 * m ≤ g2 ^ 2) :
    160 * Real.exp 1 * N * m ≤ (N : ℝ) / 2 * g2 ^ 2 := by
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ N / 2)
  linarith

/-- **`U(N)` lattice gauge theory at strong coupling on the hypercubic torus** of any dimension
`d ≥ 2` and any side `L ≥ 4`, `N ≥ 1`, without a truncation of the links. Let `g⁴ ≥ 320 e (d - 1)`
and `δ = N (g²/4 - 16 e (d - 1)/g²)`. Then `δ ≥ N g²/5`; the ground-state energy `E₀` of the
gauge-invariant states is that of all states; **the mass gap** is at least `4 δ`; and the energy of
a static quark and a static antiquark at a distance `R` lies between `E₀ + δ R` and `E₀ + (g² N/4)
R`:
**linear confinement**. The constants do not depend on `L`. The lattice spacing is fixed; this is
not a statement about the continuum theory. Source of the Hamiltonian: arXiv:1503.02312v2,
`eq:KS_Ham`. -/
theorem strongCoupling_hypercubicTorus_unitary (hT : IsColourBasis T) {L d : ℕ} [NeZero L]
    (hL : 4 ≤ L) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (d - 1 : ℕ) ≤ g2 ^ 2) :
    let Λ := hypercubicTorus L d
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2)
    let H := hamiltonian Λ hT g2 (hypercubicSquares L d)
    let E₀ := groundEnergy Λ (noMatter _ (unitaryHom n)) (noMatterBasis _) μ H
    g2 * Fintype.card n / 5 ≤ δ ∧
      minMaxValue (noMatterBasis _) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤
        minMaxValue (noMatterBasis _) μ H (system Λ (noMatter _ (unitaryHom n))).physical 1 ∧
      ∀ (x y : Fin d → ZMod L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair (unitaryHom n) x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair (unitaryHom n) x y) T g2 (hypercubicSquares L d)) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 * Fintype.card n / 4 * p.length) := by
  have h := strongCoupling_hypercubicTorus_of_hasLinkGap continuous_unitaryHom
    unitaryHom_mem_unitaryGroup μ hT (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two
    neg_one_mem_center_unitaryGroup (by norm_num) unitaryHom_neg_one hd hg
    (strongCoupling_unitary _ hstrong) hL
  rwa [excitedLinkEnergy_unitary,
    show 4 / 5 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n / 5 by ring,
    show g2 / 2 * ((Fintype.card n : ℝ) / 2) = g2 * Fintype.card n / 4 by ring] at h

/-- **`U(N)` lattice gauge theory at strong coupling on the open hypercubic lattice**
`{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2`: the statements and the constants of
`LGT.YangMills.strongCoupling_hypercubicTorus_unitary`. The lattice spacing is fixed; this is not a
statement about the continuum theory. -/
theorem strongCoupling_hypercubicOpen_unitary (hT : IsColourBasis T) {L d : ℕ}
    (hL : 2 ≤ L) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (d - 1 : ℕ) ≤ g2 ^ 2) :
    let Λ := hypercubicOpen L d
    let δ := Fintype.card n * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2)
    let H := hamiltonian Λ hT g2 (hypercubicOpenSquares L d)
    let E₀ := groundEnergy Λ (noMatter _ (unitaryHom n)) (noMatterBasis _) μ H
    g2 * Fintype.card n / 5 ≤ δ ∧
      minMaxValue (noMatterBasis _) μ H ⊤ 0 = E₀ ∧
      E₀ + 4 * δ ≤
        minMaxValue (noMatterBasis _) μ H (system Λ (noMatter _ (unitaryHom n))).physical 1 ∧
      ∀ (x y : Fin d → Fin L) (p : Λ.Path x y), x ≠ y →
        (∀ q : Λ.Path x y, p.length ≤ q.length) →
        groundEnergy Λ (quarkPair (unitaryHom n) x y) (pairBasis n x y) μ
            (staticHamiltonian Λ (quarkPair (unitaryHom n) x y) T g2 (hypercubicOpenSquares L d)) ∈
          Set.Icc (E₀ + δ * p.length) (E₀ + g2 * Fintype.card n / 4 * p.length) := by
  have h := strongCoupling_hypercubicOpen_of_hasLinkGap continuous_unitaryHom
    unitaryHom_mem_unitaryGroup μ hT (hasLinkGap_unitary hT) hT.sum_mul_self_eq_card_div_two
    neg_one_mem_center_unitaryGroup (by norm_num) unitaryHom_neg_one hd hg
    (strongCoupling_unitary _ hstrong) hL
  rwa [excitedLinkEnergy_unitary,
    show 4 / 5 * (g2 / 2 * ((Fintype.card n : ℝ) / 2)) = g2 * Fintype.card n / 5 by ring,
    show g2 / 2 * ((Fintype.card n : ℝ) / 2) = g2 * Fintype.card n / 4 by ring] at h

end Hypercubic

end YangMills

end LGT

end
