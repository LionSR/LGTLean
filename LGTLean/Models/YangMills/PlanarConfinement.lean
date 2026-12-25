/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.LevelCuts
import LGTLean.Models.YangMills.CoulombLowerBound
import LGTLean.Models.YangMills.UnitaryStrongCoupling

/-!
# Confinement at every coupling in two dimensions of space

Let the gauge group contain the scalar phases, as `U(N)` does, and let `V(x, y)` be the energy of a
static quark at `x` and a static antiquark at `y`, minus the energy of the vacuum, for the
Kogut–Susskind Hamiltonian on a finite lattice. With the cuts of
`LGTLean/Gauge/Lattices/LevelCuts.lean`, the bound of
`LGTLean/Models/YangMills/CoulombLowerBound.lean` gives, for every coupling `g² > 0`, every family
of plaquettes and every size of the lattice, with `R` the maximum distance of `x` and `y`:

* on the hypercubic lattice in `d` dimensions, periodic or open,
  `V ≥ (g²/(8 N d)) Σ_{k<R} (2k+1)^{-(d-1)}`
  (`LGT.YangMills.groundEnergy_add_sum_le_hypercubicTorus`,
  `LGT.YangMills.groundEnergy_add_sum_le_hypercubicOpen`); this is linear in `R` for `d = 1` and
  bounded in `R` for `d ≥ 3`;
* in two dimensions, for `U(N)`, `V ≥ (g²/(32 N)) log(2R + 1)`: **the potential is unbounded at
  every coupling** (`LGT.YangMills.groundEnergy_add_log_le_squareTorus_unitary`,
  `LGT.YangMills.groundEnergy_add_log_le_squareOpen_unitary`);
* on the `M × W` torus, `V ≥ (g²/(8 N W)) R` for the distance `R` along the first direction: a
  linear potential on strips of fixed width
  (`LGT.YangMills.groundEnergy_add_mul_dist_le_rectangularTorus`).

The lattice spacing is fixed; these are not statements about the continuum limit. In two dimensions
the potential is expected to be linear, so the logarithm is not optimal.

*Source.* Not in the sources of this library. The Euclidean analogue of the logarithmic bound is
classical, see `LGTLean/Models/YangMills/CoulombLowerBound.lean`; for the Wilson action of `U(1)` in
three dimensions an area law at every coupling is stated in arXiv:2611.38488.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

/-! ### The sum over the cuts of the square lattice -/

/-- The sum over the cuts between the squares around a vertex grows like the logarithm:
`Σ_{k < R} 1 / (4 (2k + 1)) ≥ log(2R + 1) / 8`. -/
theorem log_le_sum_inv_cut (R : ℕ) :
    Real.log (2 * R + 1) / 8 ≤
      ∑ k ∈ Finset.range R, ((2 * 2 * (2 * k + 1) ^ (2 - 1) : ℕ) : ℝ)⁻¹ := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < 2 * R + 1 := by positivity
    have h2 : Real.log (2 * (R + 1 : ℕ) + 1) ≤ Real.log (2 * R + 1) + 2 / (2 * R + 1) := by
      have h3 := Real.log_le_sub_one_of_pos (x := (2 * (R + 1 : ℕ) + 1) / (2 * R + 1))
        (by positivity)
      rw [Real.log_div (by positivity) h1.ne'] at h3
      have h4 : (2 * ((R + 1 : ℕ) : ℝ) + 1) / (2 * R + 1) - 1 = 2 / (2 * R + 1) := by
        push_cast
        field_simp
        ring
      linarith
    have h5 : (((2 * 2 * (2 * R + 1) ^ (2 - 1) : ℕ) : ℝ))⁻¹ = 2 / (2 * R + 1) / 8 := by
      push_cast
      field_simp
      norm_num
    rw [h5]
    linarith

namespace YangMills

open RepFunctions

section Lattices

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {D : G →* Matrix n n ℂ} (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
  {γ : ℝ → G} (hγ : IsOneParameter D 1 γ) {P : Type*} [Fintype P] {g2 : ℝ} (hg : 0 < g2)

include hD hU hT hγ hg

/-- **The static potential on the hypercubic torus of dimension `d`, at every coupling.** -/
theorem groundEnergy_add_sum_le_hypercubicTorus {L d : ℕ} [NeZero L] (hd : 0 < d)
    (plaq : P → Σ x, (hypercubicTorus L d).Path x x) {x y : Fin d → ZMod L} (hxy : x ≠ y)
    (p : (hypercubicTorus L d).Path x y) :
    groundEnergy (hypercubicTorus L d) (noMatter _ D) (noMatterBasis _) μ
        (hamiltonian (hypercubicTorus L d) hT g2 plaq) +
      g2 / (4 * Fintype.card n) * ∑ k ∈ Finset.range (maxLevel (fun i ↦ torusDist (x i)) y),
        ((2 * d * (2 * k + 1) ^ (d - 1) : ℕ) : ℝ)⁻¹ ≤
    groundEnergy (hypercubicTorus L d) (quarkPair D x y) (pairBasis n x y) μ
      (staticHamiltonian (hypercubicTorus L d) (quarkPair D x y) T g2 plaq) :=
  groundEnergy_add_sum_cut_le_quarkPair hD hU (hypercubicTorus L d) μ hT hγ plaq hg hxy p
    (hypercubicTorus_level x)
    (Nat.le_zero.1 (maxLevel_le fun i ↦ (torusDist_self (x i)).le)) le_rfl
    (fun k _ ↦ by positivity) fun k _ ↦ by exact_mod_cast card_levelCut_hypercubicTorus_le x k

/-- **The static potential on the open hypercubic lattice of dimension `d`, at every coupling.** -/
theorem groundEnergy_add_sum_le_hypercubicOpen {L d : ℕ} (hd : 0 < d)
    (plaq : P → Σ x, (hypercubicOpen L d).Path x x) {x y : Fin d → Fin L} (hxy : x ≠ y)
    (p : (hypercubicOpen L d).Path x y) :
    groundEnergy (hypercubicOpen L d) (noMatter _ D) (noMatterBasis _) μ
        (hamiltonian (hypercubicOpen L d) hT g2 plaq) +
      g2 / (4 * Fintype.card n) * ∑ k ∈ Finset.range (maxLevel (fun i ↦ segmentDist (x i)) y),
        ((2 * d * (2 * k + 1) ^ (d - 1) : ℕ) : ℝ)⁻¹ ≤
    groundEnergy (hypercubicOpen L d) (quarkPair D x y) (pairBasis n x y) μ
      (staticHamiltonian (hypercubicOpen L d) (quarkPair D x y) T g2 plaq) :=
  groundEnergy_add_sum_cut_le_quarkPair hD hU (hypercubicOpen L d) μ hT hγ plaq hg hxy p
    (hypercubicOpen_level x)
    (Nat.le_zero.1 (maxLevel_le fun i ↦ by simp [segmentDist])) le_rfl
    (fun k _ ↦ by positivity) fun k _ ↦ by exact_mod_cast card_levelCut_hypercubicOpen_le x k

/-- **Linear confinement on a cylinder, at every coupling.** -/
theorem groundEnergy_add_mul_dist_le_rectangularTorus {M N : ℕ} [NeZero M] [NeZero N]
    (plaq : P → Σ x, (rectangularTorus M N).Path x x) {x y : ZMod M × ZMod N} (hxy : x ≠ y)
    (p : (rectangularTorus M N).Path x y) :
    groundEnergy (rectangularTorus M N) (noMatter _ D) (noMatterBasis _) μ
        (hamiltonian (rectangularTorus M N) hT g2 plaq) +
      g2 / (8 * Fintype.card n * N) * torusDist x.1 y.1 ≤
    groundEnergy (rectangularTorus M N) (quarkPair D x y) (pairBasis n x y) μ
      (staticHamiltonian (rectangularTorus M N) (quarkPair D x y) T g2 plaq) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine le_trans (add_le_add_right (le_of_eq ?_) _)
    (groundEnergy_add_sum_cut_le_quarkPair hD hU (rectangularTorus M N) μ hT hγ plaq hg hxy p
      (A := fun _ ↦ ((2 * N : ℕ) : ℝ)) (rectangularTorus_level x) (torusDist_self x.1) le_rfl
      (fun k _ ↦ by exact_mod_cast Nat.mul_pos two_pos (NeZero.pos N))
      fun k _ ↦ by exact_mod_cast card_levelCut_rectangularTorus_le x k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  field_simp
  ring

end Lattices

/-! ### The gauge group `U(N)` -/

section Unitary

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (unitaryGroup n ℂ)] [BorelSpace (unitaryGroup n ℂ)]
  (μ : Measure (unitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (unitaryHom n)}
  (hT : IsColourBasis T) {P : Type*} [Fintype P] {g2 : ℝ} (hg : 0 < g2)

include hT hg

/-- **Confinement in `U(N)` lattice gauge theory in two dimensions of space, at every coupling.** -/
theorem groundEnergy_add_log_le_squareTorus_unitary {L : ℕ} [NeZero L]
    (plaq : P → Σ x, (hypercubicTorus L 2).Path x x) {x y : Fin 2 → ZMod L} (hxy : x ≠ y)
    (p : (hypercubicTorus L 2).Path x y) :
    groundEnergy (hypercubicTorus L 2) (noMatter _ (unitaryHom n)) (noMatterBasis _) μ
        (hamiltonian (hypercubicTorus L 2) hT g2 plaq) +
      g2 / (32 * Fintype.card n) * Real.log (2 * maxLevel (fun i ↦ torusDist (x i)) y + 1) ≤
    groundEnergy (hypercubicTorus L 2) (quarkPair (unitaryHom n) x y) (pairBasis n x y) μ
      (staticHamiltonian (hypercubicTorus L 2) (quarkPair (unitaryHom n) x y) T g2 plaq) := by
  obtain ⟨γ, hγ⟩ := exists_isOneParameter_unitary (n := n) Matrix.isHermitian_one
  refine le_trans (add_le_add_right ?_ _) (groundEnergy_add_sum_le_hypercubicTorus
    continuous_unitaryHom unitaryHom_mem_unitaryGroup μ hT hγ hg two_pos plaq hxy p)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_le_sum_inv_cut _)
    (by positivity))
  ring

/-- **Confinement in `U(N)` lattice gauge theory on the open square lattice, at every coupling.** -/
theorem groundEnergy_add_log_le_squareOpen_unitary {L : ℕ}
    (plaq : P → Σ x, (hypercubicOpen L 2).Path x x) {x y : Fin 2 → Fin L} (hxy : x ≠ y)
    (p : (hypercubicOpen L 2).Path x y) :
    groundEnergy (hypercubicOpen L 2) (noMatter _ (unitaryHom n)) (noMatterBasis _) μ
        (hamiltonian (hypercubicOpen L 2) hT g2 plaq) +
      g2 / (32 * Fintype.card n) * Real.log (2 * maxLevel (fun i ↦ segmentDist (x i)) y + 1) ≤
    groundEnergy (hypercubicOpen L 2) (quarkPair (unitaryHom n) x y) (pairBasis n x y) μ
      (staticHamiltonian (hypercubicOpen L 2) (quarkPair (unitaryHom n) x y) T g2 plaq) := by
  obtain ⟨γ, hγ⟩ := exists_isOneParameter_unitary (n := n) Matrix.isHermitian_one
  refine le_trans (add_le_add_right ?_ _) (groundEnergy_add_sum_le_hypercubicOpen
    continuous_unitaryHom unitaryHom_mem_unitaryGroup μ hT hγ hg two_pos plaq hxy p)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_le_sum_inv_cut _)
    (by positivity))
  ring

end Unitary

end YangMills

end LGT

end
