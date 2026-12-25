/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.Determinant
import LGTLean.Models.Orbifold.InfiniteMass

/-!
# The infinite-mass limit of the orbifold lattice: proofs

The definitions and the statements repeat those of `Challenge.lean`. The library has an arbitrary
finite periodic lattice; the lemmas below specialize it to the torus and the matrices with the
indices `Fin N`. The proofs are `LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMean_le`,
`LGT.Orbifold.tendsto_orbifoldMean_detObservable` and `LGT.Orbifold.wilsonMean_detObservable`.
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

/-! ### Comparison with the library -/

section Bridge

/-- The couplings as those of the library. -/
def Couplings.toLib (P : Couplings) : LGT.Orbifold.Couplings :=
  ⟨P.a, P.aₜ, P.g, P.γ, P.a_pos, P.aₜ_pos, P.g_pos⟩

theorem scale_eq (P : Couplings) : P.toLib.scale (Fin d) = P.scale d := by
  rw [LGT.Orbifold.Couplings.scale, Couplings.scale, Fintype.card_fin]
  rfl

theorem trSq_eq (A : Mat N) : trSq A = ‖A‖ ^ 2 := LGT.Orbifold.re_trace_mul_conjTranspose A

variable [NeZero ℓ] [NeZero T] (P : Couplings)

theorem kineticAction_eq (Z : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → Mat N) :
    kineticAction P Z U =
      LGT.Orbifold.kineticAction (LGT.Orbifold.torusLattice d ℓ T) P.toLib Z U := by
  have h (x : Site d ℓ T) (j : Fin d) :
      ((LGT.Orbifold.torusLattice d ℓ T).space j).symm x = x - spaceStep j := by
    rw [sub_eq_add_neg]; rfl
  simp only [kineticAction, LGT.Orbifold.kineticAction, trSq_eq, h, Fintype.card_fin]
  rfl

theorem orbifoldAction_eq (m2 mU2 : ℝ) (Z : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → Mat N) :
    orbifoldAction P m2 mU2 Z U =
      LGT.Orbifold.orbifoldAction (LGT.Orbifold.torusLattice d ℓ T) P.toLib m2 mU2 Z U := by
  rw [orbifoldAction, LGT.Orbifold.orbifoldAction, kineticAction_eq, massAction,
    LGT.Orbifold.massAction, LGT.Orbifold.linearAction, scale_eq, Fintype.card_fin,
    Fintype.card_fin, sub_eq_add_neg]
  simp only [← trSq_eq]
  rfl

theorem wilsonAction_eq (V : SpatialLink d ℓ T → Mat N) (U : Site d ℓ T → Mat N) :
    wilsonAction P V U =
      LGT.Orbifold.wilsonAction (LGT.Orbifold.torusLattice d ℓ T) P.toLib V U := by
  simp only [wilsonAction, LGT.Orbifold.wilsonAction, scale_eq, Fintype.card_fin]
  rfl

theorem hasGaussianGrowth_toLib {F : Observable d ℓ T N} (h : HasGaussianGrowth F) :
    LGT.Orbifold.HasGaussianGrowth F := by
  obtain ⟨C, b, h⟩ := h
  simp only [trSq_eq] at h
  refine ⟨|C|, |b|, abs_nonneg _, fun Z U ↦ (h Z U).trans ?_⟩
  have h0 : 0 ≤ ∑ l, ‖Z l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_le_mul (le_abs_self C)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self b) h0)) (Real.exp_pos _).le
    (abs_nonneg C)

variable [MeasurableSpace (SU N)] (ν : Measure (SU N))

theorem orbifoldMean_eq (μ : Measure (SpatialLink d ℓ T → Mat N)) (m2 mU2 : ℝ)
    (F : Observable d ℓ T N) : orbifoldMean μ ν P m2 mU2 F =
      LGT.Orbifold.orbifoldMean μ ν (LGT.Orbifold.torusLattice d ℓ T) P.toLib m2 mU2 F := by
  have h (G : Observable d ℓ T N) : orbifoldIntegral μ ν P m2 mU2 G =
      LGT.Orbifold.orbifoldIntegral μ ν (LGT.Orbifold.torusLattice d ℓ T) P.toLib m2 mU2 G := by
    simp only [orbifoldIntegral, orbifoldAction_eq]
    rfl
  rw [orbifoldMean, h, h]
  rfl

theorem wilsonMean_eq (F : Observable d ℓ T N) : wilsonMean ν P F =
    LGT.Orbifold.wilsonMean (specialUnitaryGroup (Fin N) ℂ).subtype ν ν
      (LGT.Orbifold.torusLattice d ℓ T) P.toLib F := by
  have h (G : Observable d ℓ T N) : wilsonIntegral ν P G =
      LGT.Orbifold.wilsonIntegral (specialUnitaryGroup (Fin N) ℂ).subtype ν ν
        (LGT.Orbifold.torusLattice d ℓ T) P.toLib G := by
    simp only [wilsonIntegral, wilsonAction_eq, ← scale_eq]
    rfl
  rw [wilsonMean, h, h]
  rfl

omit [NeZero ℓ] [NeZero T] [MeasurableSpace (SU N)] in
theorem detObservable_eq (l : SpatialLink d ℓ T) : detObservable (N := N) P l =
    LGT.Orbifold.detObservable (Fin N) P.toLib l := by
  funext p
  rw [detObservable, ← scale_eq]
  rfl

end Bridge

/-! ### The theorems -/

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
  simp only [orbifoldMean_eq, wilsonMean_eq]
  exact LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMean_le ν _ P.toLib μ hr hF
    (hasGaussianGrowth_toLib hFg)

/-- **The mass `m²_U(1)` is needed.** For `m²_U(1) = 0` the expectation of `Re det (Z_l / √c)` tends
to `0` as `m² → ∞`, and in the Wilson theory it is `1`. -/
theorem orbifoldMean_det_tendsto_zero (μ : Measure (SpatialLink d ℓ T → Mat N))
    [μ.IsAddHaarMeasure] (ν : Measure (SU N)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (P : Couplings) (l : SpatialLink d ℓ T) :
    Tendsto (fun m2 ↦ orbifoldMean μ ν P m2 0 (detObservable P l)) atTop (𝓝 0) ∧
      wilsonMean ν P (detObservable P l) = 1 := by
  simp only [orbifoldMean_eq, wilsonMean_eq, detObservable_eq]
  exact ⟨LGT.Orbifold.tendsto_orbifoldMean_detObservable _ P.toLib ν μ l,
    LGT.Orbifold.wilsonMean_detObservable _ P.toLib ν l⟩

end LGTComparator.OrbifoldLimit
