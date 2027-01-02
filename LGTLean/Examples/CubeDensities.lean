/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCorner

/-!
# The densities of the excitations in the lowest states, in every dimension

The theory in two fields of a finite group with `q` elements on the torus `(ℤ/L)^d`, `d, L ≥ 2`. The
four densities of a state are those of the links with flux, of the plaquettes with nontrivial
holonomy, of the charges, and of the links with `g_e ≠ 1`.

* `LGT.Hypercubic.le_means`: the lower bound of the energy per vertex, for every state and all
  couplings `≥ 0`. For suitable couplings it says that no state has small densities of two kinds of
  excitations that exclude each other.
* `LGT.Hypercubic.one_sub_vortexMean_le`, `LGT.Hypercubic.vortexMean_le`: **so in a lowest state the
  density of the links with `g_e ≠ 1` determines that of the plaquettes with nontrivial holonomy**:
  for `d a > D b`, `D = d (d - 1) / 2`, both are nearly one or both are nearly zero.
-/

open Finset

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d L : ℕ} [NeZero L]

/-- The energy per vertex of a state with its densities. -/
def meanEnergy (a b J h : ℝ) (f : EuclideanSpace ℂ (Link L d → G)) : ℝ :=
  d * a * fluxMean f + squaresPerVertex d * b *
    vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f +
      (J * chargeMean (hypercubicTorus L d) f + d * h * fieldMean f)

/-- The energy is the energy per vertex times the number of the vertices. -/
theorem re_inner_eq_meanEnergy (hd : 2 ≤ d) (a b J h : ℝ) {f : EuclideanSpace ℂ (Link L d → G)}
    (hf : f ≠ 0) : RCLike.re (inner ℂ f (twoFieldHamiltonian (hypercubicTorus L d)
      (hypercubicSquares L d) a b J h f)) = meanEnergy a b J h f * L ^ d * ‖f‖ ^ 2 := by
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := L) hd
  rw [inner_twoFieldHamiltonian, energy_eq_means a b J h hf, c0, c1, c2, meanEnergy,
    squaresPerVertex, RCLike.re_to_complex, Complex.ofReal_re]
  ring

/-- The lowest energy. -/
theorem lowest_eq_meanEnergy (hd : 2 ≤ d) {a b J h E₀ : ℝ} {f : EuclideanSpace ℂ (Link L d → G)}
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    E₀ = meanEnergy a b J h f * L ^ d := by
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := L) hd
  rw [hf.energy_eq, c0, c1, c2, meanEnergy, squaresPerVertex]
  ring

/-- **The lower bound of the energy** for every state. -/
theorem le_means (hd : 2 ≤ d) (hL : 2 ≤ L) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {f : EuclideanSpace ℂ (Link L d → G)} (hf : f ≠ 0) :
    (1 - 1 / √(Fintype.card G)) * leastOfThree d a b J h ≤ meanEnergy a b J h f := by
  obtain ⟨E, hE, h1⟩ := exists_lowest (G := G) hd ha hb hJ hh
  obtain ⟨f₀, h2⟩ := hE L hL
  have h3 := h2.lowest f
  rw [re_inner_eq_meanEnergy hd a b J h hf] at h3
  have h4 := (h1 L hL).1.trans (le_of_mul_le_mul_right h3 (by positivity))
  exact le_of_mul_le_mul_right h4 (by have := NeZero.pos L; positivity)

/-- The upper bound for a lowest state. -/
theorem meanEnergy_le (hd : 2 ≤ d) (hL : 2 ≤ L) {a b J h E₀ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {f : EuclideanSpace ℂ (Link L d → G)}
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    meanEnergy a b J h f ≤ leastOfThree d a b J h := by
  obtain ⟨E, hE, h1⟩ := exists_lowest (G := G) hd ha hb hJ hh
  obtain ⟨f₀, h2⟩ := hE L hL
  have h3 := h2.energy_le_add hf
  have h4 := hf.energy_le_add h2
  simp only [sub_self, zero_mul, add_zero] at h3 h4
  have h5 := h3.trans (h1 L hL).2
  rw [lowest_eq_meanEnergy hd hf] at h5
  exact le_of_mul_le_mul_right h5 (by have := NeZero.pos L; positivity)

/-- No state has small densities of two kinds of excitations that exclude each other. -/
theorem one_sub_le_means (hd : 2 ≤ d) (hL : 2 ≤ L) {f : EuclideanSpace ℂ (Link L d → G)}
    (hf : f ≠ 0) :
    1 - 1 / √(Fintype.card G) ≤
      fluxMean f + vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ∧
    1 - 1 / √(Fintype.card G) ≤ fluxMean f + fieldMean f ∧
    1 - 1 / √(Fintype.card G) ≤ chargeMean (hypercubicTorus L d) f + fieldMean f := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hD := squaresPerVertex_pos hd
  have e1 : (d : ℝ) * (1 / d) = 1 := mul_one_div_cancel hd0.ne'
  have e2 : squaresPerVertex d * (1 / squaresPerVertex d) = 1 := mul_one_div_cancel hD.ne'
  have i1 : (0 : ℝ) ≤ 1 / d := by positivity
  have i2 : 0 ≤ 1 / squaresPerVertex d := by positivity
  have h1 := le_means (G := G) hd hL i1 i2 le_rfl le_rfl hf
  have h2 := le_means (G := G) hd hL i1 le_rfl le_rfl i1 hf
  have h3 := le_means (G := G) hd hL le_rfl le_rfl zero_le_one i1 hf
  simp only [leastOfThree, meanEnergy, mul_zero, zero_mul, add_zero, zero_add, e1, e2, min_self,
    mul_one, one_mul] at h1 h2 h3
  refine ⟨h1, h2.trans' ?_, h3.trans' ?_⟩
  · norm_num
  · norm_num

variable {a b J h E₀ : ℝ} {f : EuclideanSpace ℂ (Link L d → G)}

/-- **Many links with `g_e ≠ 1` in a lowest state give many plaquettes with nontrivial
holonomy.** -/
theorem one_sub_vortexMean_le (hd : 2 ≤ d) (hL : 2 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h)
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    (d * a - squaresPerVertex d * b) *
        (1 - vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f) ≤
      d * a * (1 / √(Fintype.card G)) + d * h * (1 - fieldMean f) := by
  have h1 := (meanEnergy_le hd hL ha hb hJ hh hf).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := mul_le_mul_of_nonneg_left (one_sub_le_means hd hL hf.ne_zero).1
    (by positivity : 0 ≤ d * a)
  have h3 := mul_nonneg hJ (means_mem (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d)
    f).2.2.1.1
  unfold meanEnergy at h1
  linarith

/-- **Few links with `g_e ≠ 1` in a lowest state give few plaquettes with nontrivial holonomy.** -/
theorem vortexMean_le (hd : 2 ≤ d) (hL : 2 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h)
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    squaresPerVertex d * b * vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤
      (d * a + J) * (1 / √(Fintype.card G) + fieldMean f) := by
  have h1 := (meanEnergy_le hd hL ha hb hJ hh hf).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, h2, h3⟩ := one_sub_le_means hd hL hf.ne_zero
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ d * a)
  have h5 := mul_le_mul_of_nonneg_left h3 hJ
  have h6 := mul_nonneg (by positivity : 0 ≤ d * h) (means_mem (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) f).2.2.2.1
  unfold meanEnergy at h1
  linarith

/-- **The limit of the energy per vertex is Lipschitz continuous in `a`.** -/
theorem IsEnergyDensity.abs_sub_le (hd : 2 ≤ d) {a a' b J h x x' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hx : IsEnergyDensity G d a b J h x)
    (hx' : IsEnergyDensity G d a' b J h x') : |x' - x| ≤ d * |a' - a| := by
  obtain ⟨E, hE, -⟩ := exists_lowest (G := G) hd ha hb hJ hh
  obtain ⟨E', hE', -⟩ := exists_lowest (G := G) hd ha' hb hJ hh
  have key : ∀ {L : ℕ} [NeZero L] {a a' E E' : ℝ} {f f' : EuclideanSpace ℂ (Link L d → G)},
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E f →
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a' b J h E' f' →
        E' - E ≤ d * |a' - a| * L ^ d := fun {L _ a a' E E' f f'} hf hf' ↦ by
    have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
    have h1 := hf'.lowest f
    have h4 := lowest_eq_meanEnergy hd hf
    rw [re_inner_eq_meanEnergy hd a' b J h hf.ne_zero] at h1
    have h5 := le_of_mul_le_mul_right h1 hn
    obtain ⟨⟨h6, h7⟩, -⟩ := means_mem (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) f
    have h8 : (a' - a) * fluxMean f ≤ |a' - a| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h6).trans
        (mul_le_of_le_one_right (abs_nonneg _) h7)
    calc E' - E ≤ d * ((a' - a) * fluxMean f) * L ^ d := by
          rw [h4]
          unfold meanEnergy at h5 ⊢
          linarith
      _ ≤ _ := by gcongr
  refine le_of_tendsto ((hx' E' hE').sub (hx E hE)).abs ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with L hL
  have : NeZero L := ⟨by omega⟩
  obtain ⟨f, hf⟩ := hE L hL
  obtain ⟨f', hf'⟩ := hE' L hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have h1 := key hf hf'
  have h2 := key hf' hf
  rw [abs_sub_comm a a'] at h2
  rw [← sub_div, abs_div, abs_of_pos hL2, div_le_iff₀ hL2, abs_le]
  constructor <;> linarith

end LGT.Hypercubic

end
