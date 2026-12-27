/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteDispersion
import LGTLean.Examples.GlueballInfiniteSecondOrder
import LGTLean.Models.YangMills.GlueballIsolated

/-!
# The glueballs of `SU(2)` in the spectrum of the infinite lattice

For `SU(2)` in `D` dimensions at strong coupling the spectrum of the Hamiltonian of the infinite
lattice in the gauge-invariant sector consists of `0`, the energy of the vacuum, of the eigenvalues
of the matrices `M(k)` of one glueball at the real momenta `k`, and of energies that are higher by a
gap. `LGT.YangMills.exists_glueball_matrix_infinite` collects the results on the glueballs in
infinite volume, and `LGT.YangMills.exists_glueball_dispersion_infinite` those for `D = 2`, where
the matrix `M(k)` is one function `F(k)`, the dispersion relation.

The spectrum is that of `LGT.YangMills.exists_infinite_spectrum`, for a compact gauge group with
bands of one glueball on all tori. The second order of `M(k)` is special to `SU(2)`.

It is not proved here that in infinite volume there are exactly `D (D - 1) / 2` states for each
momentum, that is, that `H` on the spectral subspace of the band is the multiplication by a matrix
on the vector-valued functions of `k`.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- **The glueballs of `SU(2)` at strong coupling in infinite volume**, in every dimension `D`.
There are an orthonormal basis `b` of the functions of a link and constants `x₀, K, K', g > 0` with
the following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let
`H_L = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the torus of period `L ≥ 5` and dimension `D`.

* On every such torus the states of one glueball form a band
  (`LGT.YangMills.IsLinkBasis.IsGlueballBand`), with the matrix `ε_L(k)` at the momentum `k`, one
  row for each of the `D (D - 1) / 2` pairs of directions.
* There is one matrix `M(k)`, holomorphic for `∑_μ |Im k_μ| < 1 / 16` and with the periods `2 π`,
  such that `ε_L(k) - E_0(L)` converges to `M(k)` for `L → ∞` up to similarity, uniformly in the
  momenta `k` of the torus (`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`).
* For real `k` the matrix `M(k)` has the characteristic polynomial of a Hermitian matrix whose
  elements differ by at most `K' θ³ / a²` from those of the explicit matrix
  `3 a + LGT.YangMills.secondOrderMatrix ((2 Re β)² / a) k`. The eigenvalues of `M(k)` differ by at
  most `a min (1, g / 4)` from `3 a`.
* **For every real `k` the eigenvalues of `M(k)` are in the spectrum of the Hamiltonian of the
  infinite lattice in the gauge-invariant sector**, the closed span of the vectors `X Ω`, `Ω` the
  vacuum, for gauge-invariant quasi-local operators `X`.
* **Every other point of this spectrum** is `0`, the energy of the vacuum, or at least
  `a (3 + g / 2)`. So the lowest excitations are the bands of one glueball. -/
theorem exists_glueball_matrix_infinite [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        (∀ (L : ℕ) [NeZero L], 5 ≤ L →
          ∃ (Ψ : Fin (Fintype.card (PlaquetteIndex L D) + 1) →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (Fintype.card (PlaquetteIndex L D) + 1) → ℝ)
            (Φ : PlaquetteIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix (PlaquetteIndex L D) (PlaquetteIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
            hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) ∧
        ∃ M : (Fin D → ℂ) → Matrix (Directions D) (Directions D) ℂ,
          hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M ∧
          (∀ k : Fin D → ℝ, (∃ N : Matrix (Directions D) (Directions D) ℂ, N.IsHermitian ∧
              N.charpoly = (M fun μ ↦ k μ).charpoly ∧ ∀ q q', ‖(N - (((3 * a : ℝ) : ℂ) • 1 +
                secondOrderMatrix ((2 * β.re) ^ 2 / a) fun μ ↦ k μ)) q q'‖ ≤
                  K' * (θ ^ 3 / a ^ 2)) ∧
            ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
              ‖z - ((3 * a : ℝ) : ℂ)‖ ≤ a * min 1 (g / 4)) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) D (fundamentalCasimir (Fin 2)) a β
              (1 / 2),
            (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
              z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
            ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
              z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
                ∃ e : ℝ, z = e ∧ a * (3 + g / 2) ≤ e := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT D
  have hD : ∀ {c : ℝ}, 0 < c → 0 < distanceSum D c := fun {c} hc ↦
    (summable_distanceSum D hc).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hD8 := hD (show (0 : ℝ) < 1 / 8 by norm_num)
  have hD4 := hD (show (0 : ℝ) < 1 / 4 by norm_num)
  set K' : ℝ := blochConstant K D + K * distanceSum D (1 / 4) with hK'e
  have hbl : 0 < blochConstant K D := by
    rw [blochConstant]
    positivity
  have hK' : 0 < K' := by positivity
  have hK1 : blochConstant K D ≤ K' := le_add_of_nonneg_right (by positivity)
  have hK2 : K * distanceSum D (1 / 4) ≤ K' := le_add_of_nonneg_left hbl.le
  have hc : 4 * fundamentalCasimir (Fin 2) = 3 := by rw [fundamentalCasimir_two]; norm_num
  have hc' : ∀ a : ℝ, 4 * a * fundamentalCasimir (Fin 2) = 3 * a := fun a ↦ by
    rw [mul_right_comm, hc]
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_infinite_spectrum (hb := hb) (Q := Directions D) (dir := id)
    (ori := fun _ ↦ false) hR hT (by linarith) hx₀ hK hg fun {β a θ} ha hθ hθx hβ L _ hL ↦ by
      obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl
      exact ⟨_, Ψ, E, Φ, t, lam, h.toIsCovariantBand⟩
  refine ⟨b, C, o, hb, hR, x₁, K, K', g, hx₁, hK, hK', hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → _ := fun L _ hL ↦
    H (β := fun _ ↦ β) hL ha hθ (hθx.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)) (fun _ ↦ hβ) rfl
  obtain ⟨M, hM₀, h1, hs, h2, h3⟩ := Hx ha hθ hθx hβ
  have hM : hb.IsInfiniteBlochMatrix id (fun _ ↦ false) β a θ K g K' M :=
    ⟨hM₀.differentiableOn, hM₀.periodic, hM₀.frame, fun k hk q q' ↦
      (hM₀.norm_sub_le k hk q q').trans (mul_le_mul_of_nonneg_right hK1 hθ.le)⟩
  refine ⟨fun L _ hL ↦ hband L hL, M, hM, fun k ↦ ⟨?_, fun z hz ↦ ⟨(h1 k z hz).1, ?_⟩⟩, hs, h2, ?_⟩
  · obtain ⟨N, hN, hN', h4⟩ := hM.exists_isHermitian_second hK.le hθ.le
      (fun L _ hL ↦ ⟨_, hband L hL⟩) k
    exact ⟨N, hN, hN', fun q q' ↦ (h4 q q').trans
      (mul_le_mul_of_nonneg_right hK2 (by positivity))⟩
  · have h4 := (h1 k z hz).2
    rw [hc'] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ (min_le_left _ _)) ha.le)
  · simpa only [hc] using h3

/-- **The dispersion relation of the glueball of `SU(2)` in two dimensions in infinite volume.**
There are an orthonormal basis `b` of the functions of a link and constants `x₀, K, K', g > 0` with
the following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let
`H_L = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the torus of period `L ≥ 5` and dimension two.

* On every such torus the states of one glueball form a band
  (`LGT.YangMills.IsLinkBasis.IsGlueballBand`), with the energies `ε_L(k)` at the momenta `k` of the
  torus (`LGT.YangMills.IsLinkBasis.IsSquareDispersion`).
* There is one function `F` such that `ε_L(k) - E_0(L) - F(k)` tends to zero for `L → ∞`, uniformly
  in the momenta `k` of the torus, along all `L` and for every choice of the basis of the band. It
  is holomorphic for `|Im k_1| + |Im k_2| < 1 / 16`, real for real `k`, and has the periods `2 π`.
* `|F(k) - 3 a| ≤ K' θ ≤ a min (1, g / 4)`, and with `h = (2 Re β)² / (21 a)`,
  `|F(k) - F(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³ / a²) (2 - cos k_1 - cos k_2)` for real `k`.
* **The mass**: `|F(0) - (3 a + (3 / 35) (2 Re β)² / a)| ≤ K' θ³ / a²`.
* If `21 K' θ³ < 8 a (Re β)²`, then the minimum of `F` over the real momenta lies at `k = 0`, and
  nowhere else modulo `2 π`.
* **For every real `k` the energy `F(k)` is in the spectrum of the Hamiltonian of the infinite
  lattice in the gauge-invariant sector**, the closed span of the vectors `X Ω`, `Ω` the vacuum, for
  gauge-invariant quasi-local operators `X`.
* **Every other point of this spectrum** is `0`, the energy of the vacuum, or at least
  `a (3 + g / 2)`, while `|F(k) - 3 a| ≤ a g / 4`. So the lowest excitations are one isolated band.
-/
theorem exists_glueball_dispersion_infinite [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        (∀ (L : ℕ) [NeZero L], 5 ≤ L →
          ∃ (Ψ : Fin (Fintype.card (PlaquetteIndex L 2) + 1) →
              ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
            (E : Fin (Fintype.card (PlaquetteIndex L 2) + 1) → ℝ)
            (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
            (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
            hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
            hb.IsSquareDispersion β a θ K' E Φ t) ∧
        ∃ F : (Fin 2 → ℂ) → ℂ, hb.IsInfiniteDispersion β a θ K g K' F ∧ K' * θ ≤ a * min 1 (g / 4) ∧
          (21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∀ k : Fin 2 → ℝ,
            (F 0).re ≤ (F fun μ ↦ k μ).re ∧
              ((F fun μ ↦ k μ).re = (F 0).re → ∀ μ, Real.cos (k μ) = 1)) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2)) a β
              (1 / 2),
            (∀ k : Fin 2 → ℝ,
              (F fun μ ↦ k μ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
            ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
              z = 0 ∨ (∃ k : Fin 2 → ℝ, z = F fun μ ↦ k μ) ∨
                ∃ e : ℝ, z = e ∧ a * (3 + g / 2) ≤ e := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  have hc : 4 * fundamentalCasimir (Fin 2) = 3 := by rw [fundamentalCasimir_two]; norm_num
  have hD : 0 < distanceSum 2 (1 / 8) :=
    (summable_distanceSum 2 (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hK' : 0 < dispersionConstant K := by
    rw [dispersionConstant]
    positivity
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_infinite_spectrum (hb := hb) (Q := Directions 2) (dir := id)
    (ori := fun _ ↦ false) hR hT (by linarith) hx₀ hK hg fun {β a θ} ha hθ hθx hβ L _ hL ↦ by
      obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl
      exact ⟨_, Ψ, E, Φ, t, lam, h.toIsCovariantBand⟩
  have hx₂ : 0 < min 1 (g / 4) / dispersionConstant K :=
    div_pos (lt_min one_pos (by positivity)) hK'
  refine ⟨b, C, o, hb, hR, min x₁ (min 1 (g / 4) / dispersionConstant K), K,
    dispersionConstant K, g,
    lt_min hx₁ hx₂, hK, hK', hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  have hθ₁ := hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have hθ₂ := hθx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → _ := fun L _ hL ↦
    H (β := fun _ ↦ β) hL ha hθ (hθ₁.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)) (fun _ ↦ hβ) rfl
  obtain ⟨M, hM, -, hs, h2, h3⟩ := Hx ha hθ hθ₁ hβ
  have hF := hM.isInfiniteDispersion ha hK.le hθ.le fun L _ hL ↦ ⟨_, hband L hL⟩
  refine ⟨fun L _ hL ↦ ?_, _, hF, ?_, hF.minimum ha, hs, fun k ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨Ψ, E, Φ, t, lam, h⟩ := hband L hL
    exact ⟨Ψ, E, Φ, t, lam, h, h.isSquareDispersion hL hK.le hθ.le ha⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hK'] at hθ₂
    linarith
  · exact h2 k _ (mem_spectrum_square_iff.2 rfl)
  · refine (h3 z hz).imp_right (Or.imp (fun ⟨k, hk⟩ ↦ ⟨k, mem_spectrum_square_iff.1 hk⟩) ?_)
    rintro ⟨e, he, h4⟩
    exact ⟨e, he, by rwa [hc] at h4⟩

end YangMills

end LGT

end
