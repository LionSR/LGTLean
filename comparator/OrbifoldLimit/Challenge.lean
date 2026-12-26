/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The infinite-mass limit of the orbifold lattice

In the orbifold lattice formulation of the `SU(N)` Yang–Mills theory the spatial links are arbitrary
complex matrices `Z`, and mass terms with the parameters `m²` and `m²_U(1)` force `Z / √c`,
`c = a^{d-2} / (2 g²)`, towards `SU(N)`. Bergner and coauthors, arXiv:2506.00755v4, derive formally
in Section 3.3 that the limit `m², m²_U(1) → ∞` is the theory with the Wilson action, and
extrapolate their simulations in powers of `1 / m²`.

The statement: on the periodic lattice of any size and any number `d` of spatial dimensions, for all
`N ≥ 1` and all couplings, the expectation of an observable differs from the expectation in the
Wilson theory by at most `C / m²`, when `m²_U(1) = r m²` with a fixed `r > 0`. The source takes
`r = 1`. An observable is a `C²` function of the links that grows at most like
`exp (b Σ Tr |Z|²)`. The second statement shows that the mass `m²_U(1)` is needed: for
`m²_U(1) = 0` the limit differs for the determinant of a spatial link.

**Scope.** Euclidean theory at a fixed lattice size and fixed lattice spacings; the constant `C`
depends on them. Nothing is said about the limit `a_t → 0` of the Hamiltonian theory, the infinite
volume or the continuum limit.
-/

open Matrix MeasureTheory Filter

open scoped Matrix.Norms.Frobenius Topology

noncomputable section

namespace LGTComparator.OrbifoldLimit

/-! ### The lattice and the links -/

/-- The sites of the periodic lattice with `ℓ` sites in each of the `d` spatial directions and `T`
sites in the time direction. -/
abbrev Site (d ℓ T : ℕ) : Type := (Fin d → ZMod ℓ) × ZMod T

/-- The spatial links: the link `(x, j)` joins `x` and `x + ĵ`. -/
abbrev SpatialLink (d ℓ T : ℕ) : Type := Site d ℓ T × Fin d

/-- The `N × N` matrices. -/
abbrev Mat (N : ℕ) : Type := Matrix (Fin N) (Fin N) ℂ

/-- The group `SU(N)`. -/
abbrev SU (N : ℕ) : Type := specialUnitaryGroup (Fin N) ℂ

variable {d ℓ T N : ℕ}

/-- The unit vector `ĵ` in a spatial direction. -/
def spaceStep (j : Fin d) : Site d ℓ T := (Pi.single j 1, 0)

/-- The unit vector `t̂` in the time direction. -/
def timeStep : Site d ℓ T := (0, 1)

/-- The spatial and temporal lattice spacings `a`, `a_t`, the coupling `g_d` and the coefficient `γ`
of the linear term. -/
structure Couplings where
  /-- The spatial lattice spacing. -/
  a : ℝ
  /-- The temporal lattice spacing. -/
  aₜ : ℝ
  /-- The coupling constant `g_d`. -/
  g : ℝ
  /-- The coefficient of the linear term. -/
  γ : ℝ
  a_pos : 0 < a
  aₜ_pos : 0 < aₜ
  g_pos : 0 < g

/-- The squared scale `c = a^{d-2} / (2 g²)` of a spatial link, `eq:Z-W-U`. -/
def Couplings.scale (P : Couplings) (d : ℕ) : ℝ := P.a ^ ((d : ℤ) - 2) / (2 * P.g ^ 2)

/-- `Tr |A|² = Tr (A A†)`. -/
def trSq (A : Mat N) : ℝ := (trace (A * Aᴴ)).re

/-! ### The two actions -/

section Action

variable [NeZero ℓ] [NeZero T] (P : Couplings)

/-- The first sum of `eq:4d_lattice-action`, the kinetic and the magnetic terms, for spatial links
`Z` and temporal links `U`. -/
def kineticAction (Z : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → Mat N) : ℝ :=
  ∑ x : Site d ℓ T,
    (1 / P.aₜ * ∑ j, trSq (U x * Z (x + timeStep, j) - Z (x, j) * U (x + spaceStep j)) +
      P.g ^ 2 * P.aₜ / (2 * P.a ^ d) *
        trSq (∑ j, (Z (x, j) * (Z (x, j))ᴴ -
          (Z (x - spaceStep j, j))ᴴ * Z (x - spaceStep j, j))) +
      2 * P.g ^ 2 * P.aₜ / P.a ^ d * ∑ j, ∑ k with j < k,
        trSq (Z (x, j) * Z (x + spaceStep j, k) - Z (x, k) * Z (x + spaceStep k, j)))

/-- The term `ΔS` of `eq:deltaS_orbifold`: the mass terms with `m2 = m²` and `mU2 = m²_U(1)`, and
the linear term. -/
def massAction (m2 mU2 : ℝ) (Z : SpatialLink d ℓ T → Mat N) : ℝ :=
  m2 * P.g ^ 2 * P.aₜ * P.a ^ (2 - (d : ℤ)) / 2 *
      ∑ l, trSq (Z l * (Z l)ᴴ - (P.scale d : ℂ) • (1 : Mat N)) +
    mU2 * P.aₜ * P.a ^ ((d : ℤ) - 2) / (2 * P.g ^ 2) *
      ∑ l, ‖((P.scale d ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * (Z l).det - 1‖ ^ 2 -
    P.aₜ * P.γ * ∑ l, trSq (Z l)

/-- **The orbifold lattice action** `S_orbifold`, `eq:4d_lattice-action`. -/
def orbifoldAction (m2 mU2 : ℝ) (Z : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → Mat N) : ℝ :=
  kineticAction P Z U + massAction P m2 mU2 Z

/-- **The Wilson action** of arXiv:2506.00755v4, Section 3.1, for spatial links `V` and temporal
links `U`. -/
def wilsonAction (V : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → Mat N) : ℝ :=
  ∑ x : Site d ℓ T,
    (-(1 / P.aₜ * P.scale d) * ∑ j,
        (trace (U x * V (x + timeStep, j) * (U (x + spaceStep j))ᴴ * (V (x, j))ᴴ +
          (U x)ᴴ * V (x, j) * U (x + spaceStep j) * (V (x + timeStep, j))ᴴ)).re -
      P.aₜ * P.a ^ ((d : ℤ) - 4) / (2 * P.g ^ 2) * ∑ j, ∑ k with j < k,
        (trace (V (x, j) * V (x + spaceStep j, k) * (V (x + spaceStep k, j))ᴴ * (V (x, k))ᴴ +
          V (x, k) * V (x + spaceStep k, j) * (V (x + spaceStep j, k))ᴴ * (V (x, j))ᴴ)).re)

end Action

/-! ### Observables and expectations -/

/-- An observable: a function of the spatial and of the temporal links. -/
abbrev Observable (d ℓ T N : ℕ) : Type := (SpatialLink d ℓ T → Mat N) × (Site d ℓ T → Mat N) → ℝ

section Mean

variable [NeZero ℓ] [NeZero T]

/-- The observable grows at most like `exp (b Σ Tr |Z|²)` in the spatial links, uniformly in the
temporal links. This includes all polynomials in the entries of the links. -/
def HasGaussianGrowth (F : Observable d ℓ T N) : Prop :=
  ∃ C b : ℝ, ∀ (Z : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → SU N),
    |F (Z, fun x ↦ U x)| ≤ C * Real.exp (b * ∑ l, trSq (Z l))

variable [MeasurableSpace (SU N)]

/-- The integral with the weight `e^{-S_orbifold}`, the flat measure `μ` for the spatial links and
the Haar measure `ν` of `SU(N)` for the temporal links. -/
def orbifoldIntegral (μ : Measure (SpatialLink d ℓ T → Mat N)) (ν : Measure (SU N)) (P : Couplings)
    (m2 mU2 : ℝ) (F : Observable d ℓ T N) : ℝ :=
  ∫ Z, ∫ U : Site d ℓ T → SU N,
    F (Z, fun x ↦ U x) * Real.exp (-orbifoldAction P m2 mU2 Z fun x ↦ U x)
      ∂(Measure.pi fun _ ↦ ν) ∂μ

/-- **The expectation in the orbifold lattice theory.** -/
def orbifoldMean (μ : Measure (SpatialLink d ℓ T → Mat N)) (ν : Measure (SU N)) (P : Couplings)
    (m2 mU2 : ℝ) (F : Observable d ℓ T N) : ℝ :=
  orbifoldIntegral μ ν P m2 mU2 F / orbifoldIntegral μ ν P m2 mU2 (1 : Observable d ℓ T N)

/-- The integral with the weight `e^{-S_Wilson}` and the Haar measure `ν` of `SU(N)` for all links.
The spatial links enter the observable as `Z = √c V`. -/
def wilsonIntegral (ν : Measure (SU N)) (P : Couplings) (F : Observable d ℓ T N) : ℝ :=
  ∫ V : SpatialLink d ℓ T → SU N, ∫ U : Site d ℓ T → SU N,
    F (fun l ↦ √(P.scale d) • (V l : Mat N), fun x ↦ U x) *
      Real.exp (-wilsonAction P (fun l ↦ (V l : Mat N)) fun x ↦ U x)
      ∂(Measure.pi fun _ ↦ ν) ∂(Measure.pi fun _ ↦ ν)

/-- **The expectation in the theory with the Wilson action.** -/
def wilsonMean (ν : Measure (SU N)) (P : Couplings) (F : Observable d ℓ T N) : ℝ :=
  wilsonIntegral ν P F / wilsonIntegral ν P (1 : Observable d ℓ T N)

/-- The real part of `det (Z_l / √c)`. -/
def detObservable (P : Couplings) (l : SpatialLink d ℓ T) : Observable d ℓ T N :=
  fun p ↦ (((√(P.scale d))⁻¹ • p.1 l).det).re

end Mean

/-! ### The statements -/

variable [NeZero ℓ] [NeZero T] [NeZero N] [MeasurableSpace (SU N)] [BorelSpace (SU N)]

/-- **The infinite-mass limit of the orbifold lattice is the `SU(N)` Wilson theory, with error
`O(1 / m²)`.** Here `μ` is the flat measure, with any normalization, and `ν` the normalized Haar
measure. -/
theorem orbifoldMean_sub_wilsonMean_le (μ : Measure (SpatialLink d ℓ T → Mat N))
    [μ.IsAddHaarMeasure] (ν : Measure (SU N)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (P : Couplings) {r : ℝ} (hr : 0 < r) {F : Observable d ℓ T N} (hF : ContDiff ℝ 2 F)
    (hFg : HasGaussianGrowth F) :
    ∃ C : ℝ, ∀ᶠ m2 : ℝ in atTop,
      |orbifoldMean μ ν P m2 (r * m2) F - wilsonMean ν P F| ≤ C / m2 := by
  sorry

/-- **The mass `m²_U(1)` is needed.** For `m²_U(1) = 0` the expectation of `Re det (Z_l / √c)` tends
to `0` as `m² → ∞`, and in the Wilson theory it is `1`. -/
theorem orbifoldMean_det_tendsto_zero (μ : Measure (SpatialLink d ℓ T → Mat N))
    [μ.IsAddHaarMeasure] (ν : Measure (SU N)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (P : Couplings) (l : SpatialLink d ℓ T) :
    Tendsto (fun m2 ↦ orbifoldMean μ ν P m2 0 (detObservable P l)) atTop (𝓝 0) ∧
      wilsonMean ν P (detObservable P l) = 1 := by
  sorry

end LGTComparator.OrbifoldLimit
