/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCompleteness
import LGTLean.Examples.GlueballDensity
import LGTLean.Reduction.MeanProbe
import LGTLean.Models.YangMills.PlaquetteCovariance

/-!
# The time evolution of a plaquette excitation needs many dimensions

Let `H = a ∑_e E_e² + x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)` gauge
theory on `ℤ^D`, with `a > 0` and `x` real of either sign, in the gauge-invariant sector of the
Hilbert space of the vacuum (`hb.gaugeInvariantFlow`; the vacuum has energy `0`). For small
`|x| / a` the energies near `4 a C_F`, the electric energy of one plaquette loop with
`C_F = (N² - 1) / (2 N)`, form the first band: at real momentum `k` they are the `D (D - 1)`
eigenvalues of a matrix `M(k)` whose indices are the coordinate planes with an orientation
(`IsLinkBasis.IsInfiniteBlochMatrix`).

Let `v_j` be the vector created from the vacuum by one oriented plaquette `j = (z, q)`
(`hb.plaquetteVector`). For `ε > 0` let `R(v, ε)` be the infimum over `T > 0` of `d(T) / T`, where
`d(T)` is the least dimension of a subspace of the vacuum Hilbert space that approximates
`e^{itH} v` with norm error `ε` for `0 ≤ t ≤ T` (`UnitaryFlow.orbitRate`). For `N ≥ 3` and `D ≥ 2`
there are `x₀, ε₀ > 0` such that for `0 < |x| ≤ x₀ a`, all oriented plaquettes `j` and all `ε > 0`

    2π R(v_j, ε) ≥ (2 - (ε / ε₀)²) o_N x² / a,    o_N = oppositeExchange N > 0.

The proof uses a lower bound of the spectral weight of `v_j` in the first band, the width of the
band, and the lattice symmetries, which make the rates of all plaquettes equal.

## Main results

* `LGT.YangMills.exists_glueball_plaquette_rates`: the bound above for every oriented plaquette.
* `LGT.YangMills.exists_glueball_probe_rate`: a weaker bound for one plaquette at the origin.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

private theorem rate_of_loss {A B w m R ε₀ ε : ℝ} (hA : 0 < A) (he : 0 < ε₀)
    (hw : 2 * w ≤ m) (hB : B * ε₀ ^ 2 = A * w)
    (h : A * m ≤ B * ε ^ 2 + A * R) : (2 - (ε / ε₀) ^ 2) * w ≤ R := by
  apply le_of_mul_le_mul_left _ hA
  have eq : A * ((2 - (ε / ε₀) ^ 2) * w) = A * (2 * w) - B * ε ^ 2 := by
    calc
      _ = A * (2 * w) - A * w * (ε / ε₀) ^ 2 := by ring
      _ = _ := by rw [← hB]; field_simp
  rw [eq, sub_le_iff_le_add, add_comm]
  exact (mul_le_mul_of_nonneg_left hw hA.le).trans h

/-- **The dimension per unit time of every oriented plaquette.** Let `N ≥ 3` and `D ≥ 2`. There are
`x₀, ε₀ > 0` such that for `0 < |x| ≤ x₀ a`, every oriented plaquette `j` and every `ε > 0`, the
rate `R(v_j, ε)` is at least `(2 - (ε / ε₀)²) oppositeExchange N · x² / (2π a)`. For `ε ≤ ε₀` this
is at least `oppositeExchange N · x² / (2π a)`. -/
theorem exists_glueball_plaquette_rates {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ ε₀ : ℝ, 0 < x₀ ∧ 0 < ε₀ ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2)),
            ∀ (j : (Fin D → ℤ) × Plane D × Bool) (ε : ℝ), 0 < ε →
              (2 - (ε / ε₀) ^ 2) * (oppositeExchange N * (x ^ 2 / a)) ≤
                2 * Real.pi * (hb.vacuumFlow hs).orbitRate
                  (hb.plaquetteVector Prod.fst Prod.snd hs j) ε := by
  obtain ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, hV, hg, H⟩ :=
    exists_glueball_density hN μ R hT hD
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨y, hy, Hy⟩ := exists_coupling_bound N D (Fintype.card (Plane D × Bool))
    hc hK (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1)) hg
    (le_max_right 1 (blochConstant K D))
  have ho : 0 < oppositeExchange N :=
    (parallelExchange_pos hN).trans (parallelExchange_lt_oppositeExchange hN)
  let n := D * (D - 1)
  have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
  let p := (oppositeExchange N / V) ^ (D - 1)
  let m := (1 / 8 * ((2 * Real.pi) ^ D)⁻¹ * p) * oppositeExchange N
  let ε₀ := Real.sqrt (m / (V * n))
  have hp : 0 < p := by unfold p; positivity
  have hm : 0 < m := by unfold m; positivity
  have he : 0 < ε₀ := by unfold ε₀; positivity
  have he' : V * n * ε₀ ^ 2 = m := by
    unfold ε₀
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  refine ⟨b, C, o, hb, hR, min x₀ y, ε₀, lt_min hx₀ hy, he, ?_⟩
  intro a x ha hx hxa
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxa
  obtain ⟨hs, M, F, ht, hM, -, -, hF, -, -, -, i, hi⟩ := H ha hx hxa.1
  obtain ⟨-, hsm, hgap, -, hd⟩ := Hy (β := (x : ℂ)) ha (abs_pos.mpr hx) hxa.2 (by simp)
  choose n' Ψ E Φ t _ h _ _ using fun i : ℕ ↦ ht (i + 5) (by omega)
  obtain ⟨B, -⟩ := hM.exists_glueballRepresentation hR hT (tendsto_add_atTop_nat 5)
    (fun i ↦ by omega) h hs hg hK.le (abs_nonneg x) hsm hgap hd
  have hn' : 0 < Fintype.card (Plane D × Bool) := by
    rw [card_oriented_directions]
    exact hn
  have : Nonempty (Plane D × Bool) := Fintype.card_pos_iff.mp hn'
  have ht' : 0 < x ^ 2 / a := div_pos (sq_pos_of_ne_zero hx) ha
  let r := oppositeExchange N * (x ^ 2 / a)
  have hi' : ENNReal.ofReal p • volume.restrict (Set.Icc (F 0 i + r) (F 0 i + 3 * r)) ≤
      ENNReal.ofReal (V * (x ^ 2 / a)) • blochLevelMeasure (fun k ↦ F k i) := by
    unfold p r
    rw [ENNReal.ofReal_pow (by positivity)]
    exact hi
  have hw : 2 * r ≤ volume.real (Set.Icc (F 0 i + r) (F 0 i + 3 * r)) := by
    rw [Real.volume_real_Icc]
    exact le_max_of_le_left (by linarith)
  have hh : V * (x ^ 2 / a) * Fintype.card (Plane D × Bool) * ε₀ ^ 2 =
      1 / 8 * ((2 * Real.pi) ^ D)⁻¹ * p * r := by
    rw [card_oriented_directions]
    calc
      _ = V * n * ε₀ ^ 2 * (x ^ 2 / a) := by unfold n; ring
      _ = 1 / 8 * ((2 * Real.pi) ^ D)⁻¹ * p * r := by rw [he']; unfold m r; ring
  refine ⟨hs, fun j ε hε ↦ ?_⟩
  have heq := IsLinkBasis.plaquette_orbit_inner (hb := hb) hR hT (tendsto_add_atTop_nat 5)
    (fun i ↦ by omega) h hs hg hK.le (abs_nonneg x) hsm hgap (by simp)
  have hrate := OneParticleBand.probe_rate_of_common_inner
    (A := fun k : Fin D → ℝ ↦ M fun j ↦ k j) B hF
    (x := hb.plaquetteVector Prod.fst Prod.snd hs j) (fun q ↦ heq (0, q) j)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hp (by positivity) hε hi'
  exact rate_of_loss (by positivity) he hw hh hrate

/-- Let `N ≥ 3` and `D ≥ 2`. There are `x₀, ε₀ > 0` such that for `0 < |x| ≤ x₀ a` some oriented
plaquette `q` at the origin satisfies, for all `0 < ε ≤ ε₀`,
`R(v_q, ε) ≥ oppositeExchange N · x² / (2π D (D - 1) a)`. -/
theorem exists_glueball_probe_rate {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ ε₀ : ℝ, 0 < x₀ ∧ 0 < ε₀ ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2))
            (q : Plane D × Bool), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
              oppositeExchange N * (x ^ 2 / a) ≤
                ((D * (D - 1) : ℕ) : ℝ) * (2 * Real.pi) *
                  (hb.vacuumFlow hs).orbitRate
                    (hb.plaquetteVector Prod.fst Prod.snd hs (0, q)) ε := by
  obtain ⟨b, C, o, hb, hR, x₀, ε₀, hx₀, hε₀, H⟩ :=
    exists_glueball_plaquette_rates hN μ R hT hD
  have hn : 1 ≤ D * (D - 1) := Nat.mul_pos (by omega) (by omega)
  have hn' : 0 < Fintype.card (Plane D × Bool) := by
    rw [card_oriented_directions]
    exact hn
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp hn'
  refine ⟨b, C, o, hb, hR, x₀, ε₀, hx₀, hε₀, ?_⟩
  intro a x ha hx hxa
  obtain ⟨hs, he⟩ := H ha hx hxa
  refine ⟨hs, q, fun ε hε hle ↦ ?_⟩
  have ho : 0 < oppositeExchange N :=
    (parallelExchange_pos hN).trans (parallelExchange_lt_oppositeExchange hN)
  have h₁ : 1 ≤ 2 - (ε / ε₀) ^ 2 := by
    have := div_le_one_of_le₀ hle hε₀.le
    nlinarith [div_nonneg hε.le hε₀.le]
  refine (le_mul_of_one_le_left (by positivity) h₁).trans ((he (0, q) ε hε).trans ?_)
  rw [mul_assoc ((D * (D - 1) : ℕ) : ℝ)]
  exact le_mul_of_one_le_left (mul_nonneg (by positivity)
    (UnitaryFlow.orbitRate_nonneg _ _ _)) (by exact_mod_cast hn)

end LGT.YangMills
