/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestMinimum
import LGTLean.Models.YangMills.GlueballRestLimit

/-!
# The mass gap of the pure `SU(2)` gauge theory is the energy of a glueball at rest

On the infinite lattice `ℤ^D`, `D ≥ 2`, at strong coupling and with one coupling `β` of all
plaquettes, `|β| ≤ θ ≤ x₀ a`, let `θ³ ≤ x₀ a (Re β)²`. Then the mass gap `m` is an eigenvalue of the
matrix `M(0)` of one glueball at rest, and the least energy `E(k)` of one glueball at the momentum
`k` satisfies

`c x ∑_μ (1 - cos k_μ) ≤ E(k) - m ≤ C x ∑_μ (1 - cos k_μ)`, `x = (2 Re β)² / a`,

with constants `0 < c ≤ C` that depend on `D` only (`LGT.YangMills.exists_mass_gap_at_rest`). So
the minimum of the band is at `k = 0` and at no other momentum modulo `2 π`, and `E(k) - m` is of
the order `|k|²` near `k = 0`, with a factor between `c x` and `C x` up to constants: the glueball
has a finite and nonzero effective mass.

The condition `θ³ ≤ x₀ a (Re β)²` says that the hopping of the second order is larger than the
remainder of the third order. For real `β` and `θ = |β|` it is `|β| ≤ x₀ a`. It cannot be omitted in
this proof: for `Re β = 0` the second order vanishes.

*Proof.* The bounds hold on every torus of period `L ≥ 5`, with the eigenvalue of `ε_L(0)` for the
vector with equal components in the place of `m`
(`LGT.YangMills.IsLinkBasis.IsGlueballBand.exists_form_bounds`), and pass to the limit
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_energy`).

The lattice spacing is fixed. Nothing is said on the continuum limit.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Limit

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {D : ℕ} {β : ℂ} {a θ K g : ℝ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    (fun k ↦ C k.1) o c} {K' : ℝ} {M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ}

/-- **The least energy of one glueball in infinite volume is that at rest.** The least eigenvalue
`m` of `M(0)` satisfies `m + c₀ x s(k) ≤ E(k) ≤ m + C₀ x s(k)` for the least eigenvalue `E(k)` of
`M(k)` at all real momenta `k`, `s(k) = ∑_μ (1 - cos k_μ)`, `x = (2 Re β)² / (21 a)`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_rest_energy
    (hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M) (hD : 2 ≤ D) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ)
    (ha : 0 < a) (hsm : 2 * neighbourConstant D * tailConstant D * (K * (θ ^ 3 / a ^ 2)) ≤
      (2 * β.re) ^ 2 / (21 * a))
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ m : ℝ, (m : ℂ) ∈ spectrum ℂ (M fun μ ↦ ((0 : Fin D → ℝ) μ : ℂ)) ∧ ∀ k : Fin D → ℝ,
      (∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), m + (2 * β.re) ^ 2 / (21 * a) /
        (4 * neighbourConstant D) * ∑ μ, (1 - Real.cos (k μ)) ≤ z.re) ∧
      ∃ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.re ≤ m + (2 * β.re) ^ 2 / (21 * a) *
        (tailConstant D + 1) * ∑ μ, (1 - Real.cos (k μ)) := by
  have : Nonempty (Directions D) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩⟩
  let f := fun k : Fin D → ℝ ↦ (2 * β.re) ^ 2 / (21 * a) / (4 * neighbourConstant D) *
    ∑ μ, (1 - Real.cos (k μ))
  let p := fun k : Fin D → ℝ ↦ (2 * β.re) ^ 2 / (21 * a) * (tailConstant D + 1) *
    ∑ μ, (1 - Real.cos (k μ))
  have hf : Continuous f := by unfold f; fun_prop
  have hp : Continuous p := by unfold p; fun_prop
  obtain ⟨m, hm⟩ := hM.exists_rest_bounds (δ := 0) hf hp fun L _ hL ↦ by
    obtain ⟨n, Ψ, E, Φ, t, lam, h⟩ := hband L hL
    obtain ⟨e, he, H⟩ := h.exists_form_bounds hL hK hθ hsm ha
    refine ⟨n, Ψ, E, Φ, t, lam, e, h.toIsCovariantBand, he, fun k hk ↦ ?_⟩
    exact ⟨fun v ↦ by simpa [f] using (H k hk).1 v, (H k hk).2⟩
  exact ⟨m, spectrum_of_rest_bounds le_rfl (by simp) (by simp) hm⟩

end Limit

/-- **The mass gap of the pure `SU(2)` gauge theory at strong coupling is the energy of a glueball
at rest**, on the infinite lattice `ℤ^D`, `D ≥ 2`. There are an orthonormal basis `b` of the
functions of a link and constants `x₀, K₀, c₁, c₂ > 0` with the following property. Let `0 < a`,
`0 < θ ≤ x₀ a`, `|β| ≤ θ` and `θ³ ≤ x₀ a (Re β)²`, and let `H` be the Hamiltonian of the infinite
lattice with the electric coefficient `a` and the coupling `β` of all plaquettes, in the
gauge-invariant sector of the Hilbert space of the vacuum. There are a number `m > 0` and
numbers `E(k)`, `k ∈ ℝ^D`, such that

* `m = E(0)` is a point of the spectrum of `H`, and every point is `0` or a real number of at least
  `m`;
* `E(k)` is a point of the spectrum of `H`, and it is the least energy of one glueball at the
  momentum `k`: the least eigenvalue of the matrix `M(k)`, which is the limit of the matrices of the
  tori (`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`) and has only real eigenvalues;
* `c₁ x ∑_μ (1 - cos k_μ) ≤ E(k) - m ≤ c₂ x ∑_μ (1 - cos k_μ)`, `x = (2 Re β)² / a`;
* `|m - (3 a + (7 / 15 - (16 D - 24) / 21) x)| ≤ K₀ θ³ / a²`.

The assumptions imply `x > 0`. -/
theorem exists_mass_gap_at_rest [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K₀ K K' g c₁ c₂ : ℝ, 0 < x₀ ∧ 0 < K₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ → θ ^ 3 ≤ x₀ * a * β.re ^ 2 →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
            (1 / 2)) (M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ)
          (E : (Fin D → ℝ) → ℝ),
          hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M ∧ 0 < E 0 ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ z.im = 0 ∧ E 0 ≤ z.re) ∧
          (∀ k, (E k : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
            (E k : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) ∧
            (∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧ E k ≤ z.re) ∧
            c₁ * ((2 * β.re) ^ 2 / a) * ∑ μ, (1 - Real.cos (k μ)) ≤ E k - E 0 ∧
            E k - E 0 ≤ c₂ * ((2 * β.re) ^ 2 / a) * ∑ μ, (1 - Real.cos (k μ))) ∧
          |E 0 - (3 * a + massCoefficient D * ((2 * β.re) ^ 2 / a))| ≤
            K₀ * (θ ^ 3 / a ^ 2) := by
  classical
  obtain ⟨b, C, o, hb, hR, x₀, K, K', g, hx₀, hK, hK', hg, H⟩ :=
    exists_glueball_matrix_infinite μ R hT D
  set n : ℝ := (Fintype.card (Directions D) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hC := one_le_neighbourConstant D
  have hC0 : 0 < neighbourConstant D := one_pos.trans_le hC
  have hT0 := tailConstant_nonneg D
  set Q : ℝ := 2 * neighbourConstant D * tailConstant D * K with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨b, C, o, hb, hR, min x₀ (4 / (21 * (Q + 1))), (n + 1) * K', K, K', g,
    1 / (84 * neighbourConstant D), (tailConstant D + 1) / 21, lt_min hx₀ (by positivity), ?_,
    by positivity, by positivity, ?_⟩
  · positivity
  intro β a θ ha hθ hθx hβ hθ3
  obtain ⟨hband, M, hM, hN, hs, hin, hout⟩ := H (β := β) ha hθ
    (hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) hβ
  have hsm : 2 * neighbourConstant D * tailConstant D * (K * (θ ^ 3 / a ^ 2)) ≤
      (2 * β.re) ^ 2 / (21 * a) := by
    have h1 : θ ^ 3 ≤ 4 / (21 * (Q + 1)) * a * β.re ^ 2 := hθ3.trans (by
      gcongr
      exact min_le_right _ _)
    have h2 : (Q + 1) * (θ ^ 3 / a ^ 2) ≤ (2 * β.re) ^ 2 / (21 * a) := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (sq_nonneg a))
        (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    have h3 : 0 ≤ θ ^ 3 / a ^ 2 := by positivity
    rw [hQ] at h2
    linarith
  obtain ⟨m, hm, hE⟩ := hM.exists_rest_energy hD hK.le hθ.le ha hsm
    fun L _ hL ↦ ⟨_, hband L hL⟩
  have hx1 : ∀ s : ℝ, (2 * β.re) ^ 2 / (21 * a) / (4 * neighbourConstant D) * s =
      1 / (84 * neighbourConstant D) * ((2 * β.re) ^ 2 / a) * s := fun s ↦ by
    field_simp
    ring
  have hx2 : ∀ s : ℝ, (2 * β.re) ^ 2 / (21 * a) * (tailConstant D + 1) * s =
      (tailConstant D + 1) / 21 * ((2 * β.re) ^ 2 / a) * s := fun s ↦ by
    field_simp
  simp_rw [hx1, hx2] at hE
  -- the least energies
  have hleast : ∀ k : Fin D → ℝ, ∃ e : ℝ, (e : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) ∧
      ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), e ≤ z.re := fun k ↦ by
    obtain ⟨z, hz, -⟩ := (hE k).2
    obtain ⟨z₀, hz₀, hmin⟩ := Set.exists_min_image _ Complex.re
      (Matrix.finite_spectrum (M fun μ ↦ (k μ : ℂ))) ⟨z, hz⟩
    refine ⟨z₀.re, ?_, hmin⟩
    rwa [Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 ((hN k).2 z₀ hz₀).1)]
  choose E hE1 hE2 using hleast
  have hEm : E 0 = m := by
    have h1 := (hE 0).1 _ (hE1 0)
    simp only [Pi.zero_apply, Real.cos_zero, sub_self, Finset.sum_const_zero, mul_zero, add_zero,
      Complex.ofReal_re] at h1
    exact le_antisymm (by simpa using hE2 0 _ hm) h1
  have hE3 : ∀ k, E 0 ≤ E k := fun k ↦ by
    have h1 := (hE k).1 _ (hE1 k)
    have h2 : 0 ≤ ∑ μ, (1 - Real.cos (k μ)) :=
      Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
    have h3 : 0 ≤ 1 / (84 * neighbourConstant D) * ((2 * β.re) ^ 2 / a) *
      ∑ μ, (1 - Real.cos (k μ)) := by positivity
    rw [Complex.ofReal_re] at h1
    linarith
  have hE0 := abs_le.1 ((Complex.abs_re_le_norm _).trans ((hN 0).2 _ (hE1 0)).2)
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hE0
  have hmin1 := mul_le_mul_of_nonneg_left (min_le_left 1 (g / 4)) ha.le
  have hmin2 := mul_le_mul_of_nonneg_left (min_le_right 1 (g / 4)) ha.le
  refine ⟨hs, M, E, hM, by linarith, fun z hz ↦ ?_, fun k ↦ ⟨hin k _ (hE1 k), hE1 k,
    fun z hz ↦ ⟨((hN k).2 z hz).1, hE2 k z hz⟩, ?_, ?_⟩, ?_⟩
  · rcases hout z hz with h | ⟨k, hk⟩ | ⟨e, rfl, he⟩
    · exact .inl h
    · exact .inr ⟨((hN k).2 z hk).1, (hE3 k).trans (hE2 k z hk)⟩
    · refine .inr ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re]
      have h1 := mul_pos ha hg
      linarith
  · have h1 := (hE k).1 _ (hE1 k)
    rw [Complex.ofReal_re] at h1
    linarith
  · obtain ⟨z, hz, h1⟩ := (hE k).2
    linarith [hE2 k z hz]
  · obtain ⟨N, hN1, hN2, hN3⟩ := (hN 0).1
    have hx0 : 0 ≤ (2 * β.re) ^ 2 / a := by positivity
    have hy : 0 ≤ θ ^ 3 / a ^ 2 := by positivity
    have hδ : 0 ≤ K' * (θ ^ 3 / a ^ 2) := by positivity
    obtain ⟨z₀, hz₀, hz₀'⟩ := exists_mem_spectrum_second hD hN1 hδ hN3
    have h1 := le_re_of_mem_spectrum_second (by omega) hx0 hδ hN3
      (spectrum_eq_of_charpoly_eq hN2 ▸ hE1 0)
    have h2 := hE2 0 _ (spectrum_eq_of_charpoly_eq hN2 ▸ hz₀)
    have h3 := (abs_le.1 hz₀').2
    rw [Complex.ofReal_re] at h1 h2
    rw [← hn] at h1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩

end YangMills

end LGT

end
