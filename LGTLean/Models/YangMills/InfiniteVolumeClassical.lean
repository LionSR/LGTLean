/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ClassicalStrongCoupling
import LGTLean.Models.YangMills.InfiniteVolumeTheory

/-!
# `SU(N)`, `U(N)`, `SO(N)` and `Sp(N)` lattice gauge theory on `ℤ^d` at strong coupling

The untruncated Kogut–Susskind Hamiltonian on the infinite lattice `ℤ^d`, `d ≥ 2`,

`H = (g²/2) Σ_t E_t² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`,

for the classical groups in their defining representations, with the generators normalized by
`tr(T_a T_b) = δ_{ab}/2`. Under the condition of the first table there is **an infinite-volume
vacuum** `ω` (`LGT.YangMills.HasInfiniteVolumeVacuum`, whose parts are the fields of
`LGT.YangMills.IsInfiniteVolumeVacuum`):

* `ω` is the limit of the vacua of the finite lattices, for every sequence of boxes that exhausts
  `ℤ^d` and arbitrary boundary conditions, so that it is unique;
* `ω` is invariant under translations and gauge transformations, and the gauge transformations have
  the expectation value one;
* the correlations decay as `ρ^R` with the distance `R`;
* the evolutions `e^{itH_Λ} X e^{-itH_Λ}` in finite regions converge in the norm to a one-parameter
  group of automorphisms `τ_t` of the quasi-local operators, and `ω(τ_t(X)) = ω(X)`;
* in the Hilbert space of `ω` the Hamiltonian `O Ω ↦ [H, O] Ω` on the local vectors is **essentially
  self-adjoint**, `0` is a simple eigenvalue with the eigenvector `Ω`, and the rest of the spectrum
  is in `[Δ, ∞)`;
* on the closed span of the vectors `X Ω` for the gauge-invariant `X`, the rest of the spectrum
  is in `[4 δ, ∞)`.

With `m = d - 1`:

| group | condition | `ρ` |
|-------|-----------|-----|
| `SU(N)`, `N ≥ 2` | `320 e N² m < (N² - 1) g⁴` | `320 e N² m/((N² - 1) g⁴)` |
| `U(N)`, `N ≥ 1` | `320 e m < g⁴` | `320 e m/g⁴` |
| `SO(N)`, `N ≥ 2` | `640 e N m < (N - 1) g⁴` | `640 e N m/((N - 1) g⁴)` |
| `Sp(N)`, `N ≥ 1` | `1280 e N m < (2N + 1) g⁴` | `1280 e N m/((2N + 1) g⁴)` |

| group | `Δ` | `δ` |
|-------|-----|-----|
| `SU(N)` | `g² (N² - 1)/(5 N)` | `g² (N² - 1)/(4 N) - 16 e N m/g²` |
| `U(N)` | `g² N/5` | `N (g²/4 - 16 e m/g²)` |
| `SO(N)` | `g² (N - 1)/10` | `g² (N - 1)/8 - 16 e N m/g²` |
| `Sp(N)` | `g² (2N + 1)/10` | `g² (2N + 1)/8 - 32 e N m/g²` |

**The choice of `ρ`.** The rate `ρ` is the ratio of the two sides of the condition. It is less than
one because the inequality is strict; for finite lattices the inequality `≤` is enough for the gap.

The parameters after `T` and `d` in the statements are: the gap of the electric energy of a link,
which is the Casimir number of the defining representation, `g²`, `ρ`, `Δ`, and the gap `4 δ`.

The lattice spacing is fixed; none of this is a statement about the continuum theory.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The theorems with the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι] {g2 : ℝ}
  {d : ℕ}

/-- **The vacuum of `SU(N)` lattice gauge theory on `ℤ^d` at strong coupling**, for `N ≥ 2` and
`d ≥ 2`. Let `320 e N² (d - 1) < (N² - 1) g⁴`, and `δ = g² (N² - 1)/(4 N) - 16 e N (d - 1)/g²`.
There is a vacuum in infinite volume; its correlations decay with the rate
`ρ = 320 e N² (d - 1)/((N² - 1) g⁴)`, its essentially self-adjoint Hamiltonian has the gap
`g² (N² - 1)/(5 N)`, and the gap `4 δ` in the gauge-invariant sector. -/
theorem hasInfiniteVolumeVacuum_specialUnitary [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nontrivial n]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T) (hd : 2 ≤ d) (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * (d - 1 : ℕ) <
      ((Fintype.card n : ℝ) ^ 2 - 1) * g2 ^ 2) :
    let N : ℝ := Fintype.card n
    HasInfiniteVolumeVacuum continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ T d
      ((N ^ 2 - 1) / (2 * N)) g2 (320 * Real.exp 1 * N ^ 2 * (d - 1 : ℕ) / ((N ^ 2 - 1) * g2 ^ 2))
      (g2 * (N ^ 2 - 1) / (5 * N))
      (4 * (g2 * (N ^ 2 - 1) / (4 * N) - 16 * Real.exp 1 * N * (d - 1 : ℕ) / g2)) := by
  intro N
  have hN : (1 : ℝ) < N := Nat.one_lt_cast.2 Fintype.one_lt_card
  have hN2 : 0 < N ^ 2 - 1 := by nlinarith
  have h := hasInfiniteVolumeVacuum_of_hasLinkGap continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT (hasLinkGap_specialUnitary hT) hd hg (by
      rw [fundamentalCasimir, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      change 160 * Real.exp 1 * N * (d - 1 : ℕ) * (2 * N) < (N ^ 2 - 1) * g2 ^ 2
      linarith)
  rw [decayRate, excitedLinkEnergy, fundamentalCasimir] at h
  change HasInfiniteVolumeVacuum _ _ μ T d ((N ^ 2 - 1) / (2 * N)) g2
    (160 * Real.exp 1 * N * (d - 1 : ℕ) / ((N ^ 2 - 1) / (2 * N) * g2 ^ 2))
    (2 / 5 * ((N ^ 2 - 1) / (2 * N)) * g2)
    (4 * (g2 / 2 * ((N ^ 2 - 1) / (2 * N)) - 16 * Real.exp 1 * N * (d - 1 : ℕ) / g2)) at h
  convert h using 1 <;> field_simp <;> ring

/-- **The vacuum of `U(N)` lattice gauge theory on `ℤ^d` at strong coupling**, for `N ≥ 1` and
`d ≥ 2`. Let `320 e (d - 1) < g⁴`, and `δ = N (g²/4 - 16 e (d - 1)/g²)`. There is a vacuum in
infinite volume; its correlations decay with the rate `ρ = 320 e (d - 1)/g⁴`, its essentially
self-adjoint Hamiltonian has the gap `g² N/5`, and the gap `4 δ` in the gauge-invariant sector. -/
theorem hasInfiniteVolumeVacuum_unitary [MeasurableSpace (unitaryGroup n ℂ)]
    [BorelSpace (unitaryGroup n ℂ)] (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nonempty n] {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T) (hd : 2 ≤ d) (hg : 0 < g2)
    (hstrong : 320 * Real.exp 1 * (d - 1 : ℕ) < g2 ^ 2) :
    let N : ℝ := Fintype.card n
    HasInfiniteVolumeVacuum continuous_unitaryHom unitaryHom_mem_unitaryGroup μ T d (N / 2) g2
      (320 * Real.exp 1 * (d - 1 : ℕ) / g2 ^ 2) (g2 * N / 5)
      (4 * (N * (g2 / 4 - 16 * Real.exp 1 * (d - 1 : ℕ) / g2))) := by
  intro N
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  have h := hasInfiniteVolumeVacuum_of_hasLinkGap continuous_unitaryHom
    unitaryHom_mem_unitaryGroup μ hT (hasLinkGap_unitary hT) hd hg (by
      change 160 * Real.exp 1 * N * (d - 1 : ℕ) < N / 2 * g2 ^ 2
      nlinarith)
  rw [decayRate, excitedLinkEnergy] at h
  change HasInfiniteVolumeVacuum _ _ μ T d (N / 2) g2
    (160 * Real.exp 1 * N * (d - 1 : ℕ) / (N / 2 * g2 ^ 2)) (2 / 5 * (N / 2) * g2)
    (4 * (g2 / 2 * (N / 2) - 16 * Real.exp 1 * N * (d - 1 : ℕ) / g2)) at h
  convert h using 1 <;> field_simp <;> ring

/-- **The vacuum of `SO(N)` lattice gauge theory on `ℤ^d` at strong coupling**, for `N ≥ 2` and
`d ≥ 2`. Let `640 e N (d - 1) < (N - 1) g⁴`, and `δ = g² (N - 1)/8 - 16 e N (d - 1)/g²`. There is a
vacuum in infinite volume; its correlations decay with the rate
`ρ = 640 e N (d - 1)/((N - 1) g⁴)`, its essentially self-adjoint Hamiltonian has the gap
`g² (N - 1)/10`, and the gap `4 δ` in the gauge-invariant sector. -/
theorem hasInfiniteVolumeVacuum_specialOrthogonal [MeasurableSpace (specialOrthogonalGroup n ℝ)]
    [BorelSpace (specialOrthogonalGroup n ℝ)] (μ : Measure (specialOrthogonalGroup n ℝ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nontrivial n]
    {T : ι → lieAlgebra (specialOrthogonalHom n)} (hT : IsColourBasis T) (hd : 2 ≤ d) (hg : 0 < g2)
    (hstrong : 640 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) <
      ((Fintype.card n : ℝ) - 1) * g2 ^ 2) :
    let N : ℝ := Fintype.card n
    HasInfiniteVolumeVacuum continuous_specialOrthogonalHom specialOrthogonalHom_mem_unitaryGroup
      μ T d ((N - 1) / 4) g2 (640 * Real.exp 1 * N * (d - 1 : ℕ) / ((N - 1) * g2 ^ 2))
      (g2 * (N - 1) / 10) (4 * (g2 * (N - 1) / 8 - 16 * Real.exp 1 * N * (d - 1 : ℕ) / g2)) := by
  intro N
  have hN : (1 : ℝ) < N := Nat.one_lt_cast.2 Fintype.one_lt_card
  have hN1 : 0 < N - 1 := by linarith
  have h := hasInfiniteVolumeVacuum_of_hasLinkGap continuous_specialOrthogonalHom
    specialOrthogonalHom_mem_unitaryGroup μ hT (hasLinkGap_specialOrthogonal hT) hd hg (by
      change 160 * Real.exp 1 * N * (d - 1 : ℕ) < (N - 1) / 4 * g2 ^ 2
      linarith)
  rw [decayRate, excitedLinkEnergy] at h
  change HasInfiniteVolumeVacuum _ _ μ T d ((N - 1) / 4) g2
    (160 * Real.exp 1 * N * (d - 1 : ℕ) / ((N - 1) / 4 * g2 ^ 2)) (2 / 5 * ((N - 1) / 4) * g2)
    (4 * (g2 / 2 * ((N - 1) / 4) - 16 * Real.exp 1 * N * (d - 1 : ℕ) / g2)) at h
  convert h using 1 <;> field_simp <;> ring

/-- **The vacuum of `Sp(N)` lattice gauge theory on `ℤ^d` at strong coupling**, for `N ≥ 1` and
`d ≥ 2`. Let `1280 e N (d - 1) < (2N + 1) g⁴`, and `δ = g² (2N + 1)/8 - 32 e N (d - 1)/g²`. There is
a vacuum in infinite volume; its correlations decay with the rate
`ρ = 1280 e N (d - 1)/((2N + 1) g⁴)`, its essentially self-adjoint Hamiltonian has the gap
`g² (2N + 1)/10`, and the gap `4 δ` in the gauge-invariant sector. -/
theorem hasInfiniteVolumeVacuum_compactSymplectic [MeasurableSpace (compactSymplecticGroup n)]
    [BorelSpace (compactSymplecticGroup n)] (μ : Measure (compactSymplecticGroup n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nonempty n]
    {T : ι → lieAlgebra (compactSymplecticHom n)} (hT : IsColourBasis T) (hd : 2 ≤ d) (hg : 0 < g2)
    (hstrong : 1280 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) <
      (2 * (Fintype.card n : ℝ) + 1) * g2 ^ 2) :
    let N : ℝ := Fintype.card n
    HasInfiniteVolumeVacuum continuous_compactSymplecticHom compactSymplecticHom_mem_unitaryGroup
      μ T d ((2 * N + 1) / 4) g2 (1280 * Real.exp 1 * N * (d - 1 : ℕ) / ((2 * N + 1) * g2 ^ 2))
      (g2 * (2 * N + 1) / 10)
      (4 * (g2 * (2 * N + 1) / 8 - 32 * Real.exp 1 * N * (d - 1 : ℕ) / g2)) := by
  intro N
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  have hcard : ((Fintype.card (n ⊕ n) : ℕ) : ℝ) = 2 * N := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have h := hasInfiniteVolumeVacuum_of_hasLinkGap continuous_compactSymplecticHom
    compactSymplecticHom_mem_unitaryGroup μ hT (hasLinkGap_compactSymplectic hT) hd hg (by
      rw [hcard]
      change 160 * Real.exp 1 * (2 * N) * (d - 1 : ℕ) < (2 * N + 1) / 4 * g2 ^ 2
      linarith)
  rw [decayRate, excitedLinkEnergy, hcard] at h
  change HasInfiniteVolumeVacuum _ _ μ T d ((2 * N + 1) / 4) g2
    (160 * Real.exp 1 * (2 * N) * (d - 1 : ℕ) / ((2 * N + 1) / 4 * g2 ^ 2))
    (2 / 5 * ((2 * N + 1) / 4) * g2)
    (4 * (g2 / 2 * ((2 * N + 1) / 4) - 16 * Real.exp 1 * (2 * N) * (d - 1 : ℕ) / g2)) at h
  convert h using 1 <;> field_simp <;> ring

end YangMills

end LGT

end
