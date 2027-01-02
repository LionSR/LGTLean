/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicSquareCount
import LGTLean.Models.PureGauge.LargeGroupEnergy

/-!
# Gauge theories with a finite group of large order, in every space dimension

Let `G` be a finite group with `q` elements, abelian or not, on the torus `(ℤ/L)^d`, `d, L ≥ 2`,
with `d` links and `d (d - 1) / 2` plaquettes for every vertex.

* `LGT.GroupElement.exists_groundEnergy_dimensions`: **the lowest energy of the gauge-invariant
  states of `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b ≥ 0`, satisfies**

  `(1 - 1/√q) m L^d ≤ E₀ ≤ m L^d`, `m = min (d a) (d (d - 1) b / 2)`,

  and the lower bound holds for every eigenvector. So for large `q` the energy per vertex has a
  corner near `b = 2 a / (d - 1)`, uniformly in `L`.
* `LGT.GroupElement.crossover_dimensions`: **in every gauge-invariant ground state nearly all
  plaquettes have trivial holonomy on the one side and nearly all links no flux on the other**, with
  a density of the exceptions of at most `m / (√q s)` for couplings with
  `|d a - d (d - 1) b / 2| ≥ s`.
* `LGT.GroupElement.exists_groundEnergy_two_fields_dimensions`: the same for the energy with
  `J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` added, the gauge theory with a matter field with values in
  `G` in the unitary gauge, on all wave functions:
  `m = min (d a + d h) (min (d (d - 1) b / 2 + d h) (d a + J))`.

These are instances of `LGTLean/Models/PureGauge/LargeGroupEnergy.lean`. For `d = 2` see
`LGTLean/Examples/LargeGroupCrossover.lean` and `LGTLean/Examples/LargeGroupTwoFields.lean`.

**Scope.** This is not a phase transition at a fixed group: the bounds allow continuous changes in a
window of the relative width `1/√q`. For `d = 2` a corner of the energy at a fixed large group is
`LGT.GroupElement.exists_corner_large_group`; for `d ≥ 3` nothing of this kind is proved here.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L d : ℕ} [NeZero L]

variable (G) in
/-- The plaquettes of `(ℤ/L)^d` have four sides, and every link is in `2 (d - 1)` of them. -/
theorem hasUniformSides_hypercubic (hL : 2 ≤ L) : HasUniformSides G (hypercubicSquares L d)
    (fun p ↦ (hypercubicSquares L d p).2.links) 4 (2 * (d - 1)) := by
  have : Fact (1 < L) := ⟨hL⟩
  exact ⟨fun p e he g h h' ↦ holonomy_hypercubicSquares_unique p he g,
    card_links_hypercubicSquares, card_filter_mem_links_hypercubicSquares, by norm_num⟩

/-- At every vertex of `(ℤ/L)^d` begin `d` links. -/
theorem hasUniformLinks_hypercubic (hL : 2 ≤ L) (hd : 2 ≤ d) :
    HasUniformLinks (hypercubicTorus L d) d := by
  have : Fact (1 < L) := ⟨hL⟩
  refine ⟨hypercubic_src_ne_dst, fun v ↦ ?_, by omega⟩
  have h1 : (univ.filter fun e : (Fin d → ZMod L) × Fin d ↦ (hypercubicTorus L d).src e = v) =
      univ.map ⟨fun μ : Fin d ↦ (v, μ), fun μ ν h ↦ (Prod.ext_iff.1 h).2⟩ := by
    ext ⟨x, μ⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun h ↦ ⟨μ, Prod.ext h.symm rfl⟩, fun ⟨ν, h⟩ ↦ (Prod.ext_iff.1 h).1.symm⟩
  rw [h1, card_map, card_univ, Fintype.card_fin]

/-- The numbers of the vertices, links and plaquettes. -/
theorem cards_hypercubic (hd : 2 ≤ d) : (Fintype.card (Fin d → ZMod L) : ℝ) = L ^ d ∧
    (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) = d * L ^ d ∧
      (Fintype.card ((Fin d → ZMod L) × Plane d) : ℝ) = d * (d - 1) / 2 * L ^ d := by
  have h1 : (Fintype.card (Fin d → ZMod L) : ℝ) = L ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  have h2 : (2 * Fintype.card (Plane d) : ℝ) = d * (d - 1) := by
    have h3 := congrArg (Nat.cast (R := ℝ)) (two_mul_card_plane (d := d))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h3
    exact_mod_cast h3
  refine ⟨h1, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, h1, Fintype.card_fin, mul_comm]
  · rw [Fintype.card_prod, Nat.cast_mul, h1, ← h2]
    ring

theorem nonempty_plane (hd : 2 ≤ d) : Nonempty (Plane d) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 one_pos⟩⟩

/-- **The lowest energy of the gauge-invariant states in every dimension.** See the module
docstring. -/
theorem exists_groundEnergy_dimensions (hd : 2 ≤ d) (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (∃ (E₀ : ℝ) (φ : PureState ℂ G (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)),
      IsPhysicalGround (hypercubicTorus L d) (hypercubicSquares L d) a b E₀ φ ∧
        (1 - 1 / √(Fintype.card G)) * min (d * a) (d * (d - 1) / 2 * b) * L ^ d ≤ E₀ ∧
          E₀ ≤ min (d * a) (d * (d - 1) / 2 * b) * L ^ d) ∧
    ∀ ψ : PureState ℂ G (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d), ψ ≠ 0 → ∀ μ : ℂ,
      projectionHamiltonian G (hypercubicTorus L d) (hypercubicSquares L d) a b ψ = μ • ψ →
        ∃ x : ℝ, μ = x ∧
          (1 - 1 / √(Fintype.card G)) * min (d * a) (d * (d - 1) / 2 * b) * L ^ d ≤ x := by
  have := nonempty_plane hd
  obtain ⟨-, h1, h2⟩ := cards_hypercubic (L := L) hd
  have h3 : min (a * Fintype.card ((Fin d → ZMod L) × Fin d))
      (b * Fintype.card ((Fin d → ZMod L) × Plane d)) =
        min (d * a) (d * (d - 1) / 2 * b) * L ^ d := by
    rw [h1, h2, min_mul_of_nonneg _ _ (by positivity)]
    congr 1 <;> ring
  have h4 := exists_lowest_pure (Λ := hypercubicTorus L d)
    (hasUniformSides_hypercubic G (d := d) hL) ha hb
  rw [h3, ← mul_assoc] at h4
  exact h4

/-- **The crossover in every dimension**, sharp for large `q`. The densities are those of the links
with flux, `x`, and of the plaquettes with nontrivial holonomy, `y`. -/
theorem crossover_dimensions (hd : 2 ≤ d) (hL : 2 ≤ L) {a b E₀ s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {φ : PureState ℂ G (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)}
    (hφ : IsPhysicalGround (hypercubicTorus L d) (hypercubicSquares L d) a b E₀ φ) (hs : 0 < s) :
    let c := 1 / √(Fintype.card G : ℝ)
    let x := fluxMean (waveEquiv G _ _ φ)
    let y := vortexMean (hypercubicTorus L d) (hypercubicSquares L d) (waveEquiv G _ _ φ)
    (d * a + s ≤ d * (d - 1) / 2 * b → y ≤ c * (d * a) / s ∧ 1 - c - c * (d * a) / s ≤ x) ∧
      (d * (d - 1) / 2 * b + s ≤ d * a → x ≤ c * (d * (d - 1) / 2 * b) / s ∧
        1 - c - c * (d * (d - 1) / 2 * b) / s ≤ y) := by
  intro c x y
  have := nonempty_plane hd
  obtain ⟨-, h1, h2⟩ := cards_hypercubic (L := L) hd
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  obtain ⟨h3, h4⟩ := hφ.pure_regimes (hasUniformSides_hypercubic G (d := d) hL) ha hb
    (mul_pos hs hN)
  rw [h1, h2] at h3 h4
  have e1 : a * (d * (L : ℝ) ^ d) = d * a * L ^ d := by ring
  have e2 : b * (d * (d - 1) / 2 * (L : ℝ) ^ d) = d * (d - 1) / 2 * b * L ^ d := by ring
  rw [e1, e2, ← add_mul, ← mul_assoc, mul_div_mul_right _ _ hN.ne'] at h3 h4
  exact ⟨fun h ↦ h3 (mul_le_mul_of_nonneg_right h hN.le),
    fun h ↦ h4 (mul_le_mul_of_nonneg_right h hN.le)⟩

/-- **The lowest energy in two fields in every dimension.** See the module docstring. -/
theorem exists_groundEnergy_two_fields_dimensions (hd : 2 ≤ d) (hL : 2 ≤ L) {a b J h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f ∧
      (1 - 1 / √(Fintype.card G)) * min (d * a + d * h)
        (min (d * (d - 1) / 2 * b + d * h) (d * a + J)) * L ^ d ≤ E₀ ∧
      E₀ ≤ min (d * a + d * h) (min (d * (d - 1) / 2 * b + d * h) (d * a + J)) * L ^ d := by
  have := nonempty_plane hd
  obtain ⟨h0, h1, h2⟩ := cards_hypercubic (L := L) hd
  have h4 := exists_lowest_twoField (Λ := hypercubicTorus L d)
    (hasUniformSides_hypercubic G (d := d) hL) (hasUniformLinks_hypercubic hL hd) ha hb hJ hh
  have h3 : min (a * (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) +
      h * Fintype.card ((Fin d → ZMod L) × Fin d))
        (min (b * Fintype.card ((Fin d → ZMod L) × Plane d) +
          h * Fintype.card ((Fin d → ZMod L) × Fin d))
            (a * Fintype.card ((Fin d → ZMod L) × Fin d) + J * Fintype.card (Fin d → ZMod L))) =
      min (d * a + d * h) (min (d * (d - 1) / 2 * b + d * h) (d * a + J)) * L ^ d := by
    rw [h0, h1, h2, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
    congr 1
    · ring
    · congr 1 <;> ring
  rw [h3, ← mul_assoc] at h4
  exact h4

end LGT.GroupElement

end
