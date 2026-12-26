/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballIsolated
import LGTLean.Net.MatrixRayleigh
import LGTLean.Net.RealSpectrumLimit

/-!
# The mass gap of the `SU(2)` lattice gauge theory at strong coupling to the second order

In every dimension `D ≥ 2` let `H = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` be the Hamiltonian of the
pure `SU(2)` gauge theory on the infinite lattice `ℤ^D`, in the gauge-invariant sector of the
Hilbert space of the vacuum, with `|β| ≤ θ ≤ x₀ a`. The spectrum consists of `0` and of energies of
at least `m`, the mass gap, which is itself a point of the spectrum, and

`m = 3 a + (7 / 15 - (16 D - 24) / 21) (2 Re β)² / a + O(θ³ / a²)`

(`LGT.YangMills.exists_mass_gap_second_order`). The factor is `3 / 35` for `D = 2` and `- 71 / 105`
for `D = 3`.

*Proof.* Below `a (3 + g / 2)` the spectrum consists of `0` and of the eigenvalues of the matrices
`M(k)` of one glueball at the real momenta (`LGT.YangMills.exists_glueball_matrix_infinite`), and
these matrices are known to the second order. With the incidence matrix `B(k)` of links and
plaquettes the second order is `(7 / 15 - (8 D - 16) / 21) x - (x / 21) B(k)ᵀ B(-k)`,
`x = (2 Re β)² / a`. A link lies in plaquettes with `D - 1` pairs of directions, so `B(k)ᵀ B(-k)`
has at most the norm `8 (D - 1)`, and this is its eigenvalue at `k = 0` for the vector with equal
components.

For `D = 2` the factor `3 / 35` is that of the perturbative calculation of Dahmen,
arXiv:hep-lat/9412080v1, equations (1.27)–(1.29), with `a = 1` and `κ² = (2 Re β)²`; there the
remainder is not estimated. No published value for `D = 3` was found.

The lattice spacing is fixed and the coupling is strong. Nothing is said on the continuum limit.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The coefficient of `(2 Re β)² / a` in the mass gap of the pure `SU(2)` gauge theory. -/
def massCoefficient (D : ℕ) : ℝ := 7 / 15 - (16 * D - 24) / 21

theorem massCoefficient_two : massCoefficient 2 = 3 / 35 := by
  norm_num [massCoefficient]

theorem massCoefficient_three : massCoefficient 3 = -(71 / 105) := by
  norm_num [massCoefficient]

section Matrix

variable {D : ℕ} {N : Matrix (Directions D) (Directions D) ℂ} {a x δ : ℝ}

private theorem smul_one_add_mulVec (k : Fin D → ℂ) (v : Directions D → ℂ) :
    (((3 * a : ℝ) : ℂ) • 1 + secondOrderMatrix x k) *ᵥ v =
      ((3 * a : ℝ) : ℂ) • v + secondOrderMatrix x k *ᵥ v := by
  rw [add_mulVec, smul_mulVec, one_mulVec]

/-- **The energies of one glueball are at least those at rest**, up to the error. -/
theorem le_re_of_mem_spectrum_second (hD : 1 ≤ D) (hx : 0 ≤ x) (hδ : 0 ≤ δ) {k : Fin D → ℝ}
    (hN : ∀ q q', ‖(N - (((3 * a : ℝ) : ℂ) • 1 + secondOrderMatrix x fun μ ↦ k μ)) q q'‖ ≤ δ)
    {z : ℂ} (hz : z ∈ spectrum ℂ N) :
    3 * a + massCoefficient D * x - Fintype.card (Directions D) * δ ≤ z.re := by
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (mem_spectrum_iff_det.1 hz)
  rw [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hv'
  refine sub_le_re_of_mulVec_eq hδ hN (fun v ↦ ?_) hv hv'
  have h1 := secondOrderMatrix_form_ge hD hx k v
  have h2 : ∑ q, starRingEnd ℂ (v q) *
      ((((3 * a : ℝ) : ℂ) • 1 + secondOrderMatrix x fun μ ↦ (k μ : ℂ)) *ᵥ v) q =
        ((3 * a * ∑ q, ‖v q‖ ^ 2 : ℝ) : ℂ) +
          ∑ q, starRingEnd ℂ (v q) * (secondOrderMatrix x (fun μ ↦ (k μ : ℂ)) *ᵥ v) q := by
    rw [smul_one_add_mulVec, Complex.ofReal_mul (3 * a), Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [h2, Complex.add_re, Complex.ofReal_re, massCoefficient, add_mul]
  linarith

/-- **There is a glueball at rest with the least energy**, up to the error. -/
theorem exists_mem_spectrum_second (hD : 2 ≤ D) (hH : N.IsHermitian) (hδ : 0 ≤ δ)
    (hN : ∀ q q', ‖(N - (((3 * a : ℝ) : ℂ) • 1 +
      secondOrderMatrix x fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ))) q q'‖ ≤ δ) :
    ∃ z : ℝ, (z : ℂ) ∈ spectrum ℂ N ∧
      |z - (3 * a + massCoefficient D * x)| ≤ Fintype.card (Directions D) * δ := by
  have hQ : Nonempty (Directions D) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩⟩
  obtain ⟨i, hi⟩ := exists_abs_eigenvalue_sub_le (c := 3 * a + massCoefficient D * x) hH hδ hN
    (w := fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary _))) (by
      rw [smul_one_add_mulVec, secondOrderMatrix_zero_mulVec (by omega), ← add_smul,
        ← Complex.ofReal_add, massCoefficient])
  refine ⟨hH.eigenvalues i, ?_, hi⟩
  rw [hH.spectrum_eq_image_range]
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end Matrix

/-- **The mass gap of the pure `SU(2)` gauge theory at strong coupling to the second order**, on the
infinite lattice `ℤ^D`, `D ≥ 2`. There are an orthonormal basis `b` of the functions of a link and
constants `x₀, K > 0` with the following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and
let `H` be the Hamiltonian of the infinite lattice with the electric coefficient `a` and the
coupling `β` of all plaquettes, in the gauge-invariant sector of the Hilbert space of the vacuum.
There is a number `m > 0` such that

* `m` is a point of the spectrum of `H`, and every other point is `0` or a real number larger than
  `m`;
* `|m - (3 a + (7 / 15 - (16 D - 24) / 21) (2 Re β)² / a)| ≤ K θ³ / a²`. -/
theorem exists_mass_gap_second_order [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
            (1 / 2)) (m : ℝ), 0 < m ∧
          (m : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          |m - (3 * a + massCoefficient D * ((2 * β.re) ^ 2 / a))| ≤ K * (θ ^ 3 / a ^ 2) := by
  classical
  obtain ⟨b, C, o, hb, hR, x₀, K, K', g, hx₀, hK, hK', hg, H⟩ :=
    exists_glueball_matrix_infinite μ R hT D
  set n : ℝ := (Fintype.card (Directions D) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨b, C, o, hb, hR, min x₀ (min 1 (g / 8)), (n + 1) * K',
    lt_min hx₀ (lt_min one_pos (by positivity)), by positivity, ?_⟩
  intro β a θ ha hθ hθx hβ
  obtain ⟨-, M, hM, hN, hs, hin, hout⟩ := H (β := β) ha hθ
    (hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) hβ
  set x : ℝ := (2 * β.re) ^ 2 / a with hx
  set y : ℝ := θ ^ 3 / a ^ 2 with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hδ : 0 ≤ K' * y := by positivity
  have hnK : n * (K' * y) ≤ (n + 1) * K' * y := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ
  set c : ℝ := 3 * a + massCoefficient D * x with hc
  -- the second order is small compared with the gap of the other levels
  have hsmall : massCoefficient D * x ≤ a * (g / 2) := by
    have h1 : massCoefficient D ≤ 1 := by
      have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
      rw [massCoefficient]
      linarith
    have h2 : β.re ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm β).trans hβ) 2
    have h3 : θ ≤ a := by
      refine hθx.trans (mul_le_of_le_one_left ha.le ?_)
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h4 : θ ≤ g / 8 * a := hθx.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) ha.le)
    have h5 : x ≤ a * (g / 2) := by
      rw [hx, div_le_iff₀ ha]
      nlinarith
    exact (mul_le_of_le_one_left hx0 h1).trans h5
  have hlow : ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
      z = 0 ∨ max (2 * a) (c - n * (K' * y)) ≤ z.re := fun z hz ↦ by
    rcases hout z hz with h | ⟨k, hk⟩ | ⟨e, rfl, he⟩
    · exact .inl h
    · obtain ⟨⟨N, -, hN2, hN3⟩, h4⟩ := hN k
      refine .inr (max_le ?_ (le_re_of_mem_spectrum_second (by omega) hx0 hδ hN3
        (spectrum_eq_of_charpoly_eq hN2 ▸ hk)))
      have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (h4 z hk).2)).1
      have h6 := mul_le_mul_of_nonneg_left (min_le_left 1 (g / 4)) ha.le
      rw [Complex.sub_re, Complex.ofReal_re] at h5
      linarith
    · refine .inr ?_
      rw [Complex.ofReal_re]
      have h5 := mul_nonneg hn0 hδ
      have h6 := mul_pos ha hg
      exact max_le (by linarith) (by linarith)
  obtain ⟨N, hN1, hN2, hN3⟩ := (hN 0).1
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_mem_spectrum_second hD hN1 hδ hN3
  have hz₁ : (z₀ : ℂ) ∈ spectrum ℂ (M fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ)) :=
    spectrum_eq_of_charpoly_eq hN2 ▸ hz₀
  have hz₂ := hin 0 _ hz₁
  have hz₃ : z₀ ≠ 0 := fun h0 ↦ by
    have h5 := ((hN 0).2 _ hz₁).2
    rw [h0, Complex.ofReal_zero, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h5
    have h6 := mul_le_mul_of_nonneg_left (min_le_left 1 (g / 4)) ha.le
    linarith
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := exists_least_mem_spectrumSet
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator
    (lt_max_of_lt_left (by positivity : 0 < 2 * a)) hlow hz₂ hz₃
  refine ⟨hs, m, (by positivity : 0 < 2 * a).trans_le ((le_max_left _ _).trans hm2), hm1,
    fun z hz ↦ (hm4 z hz).imp_right fun h ↦ ⟨im_eq_zero_of_mem_spectrumSet
      (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz, h⟩, ?_⟩
  have h1 := (le_max_right _ _).trans hm2
  have h2 := (abs_le.1 hz₀').2
  rw [← hn] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end YangMills

end LGT

end
