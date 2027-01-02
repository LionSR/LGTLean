/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballEdge
import LGTLean.Models.YangMills.GlueballList
import LGTLean.Reduction.EnergyCount

/-!
# Counting glueball energies near the mass on large tori

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)`
gauge theory on `ℤ^D`, with `a > 0` and `x` real, in the gauge-invariant sector of the Hilbert
space of the vacuum (`hb.gaugeInvariantFlow`; the vacuum has energy `0`). For small `|x| / a` the
energies near `4 a C_F`, the electric energy of one plaquette loop with `C_F = (N² - 1) / (2 N)`,
form the first band: at real momentum `k` they are the `D (D - 1)` eigenvalues of a matrix `M(k)`
whose indices are the coordinate planes with an orientation (`IsLinkBasis.IsInfiniteBlochMatrix`).
Let `N ≥ 3`, `D ≥ 2` and `0 < |x| ≤ x₀ a`, with `x > 0` if `N = 3`, and let `E(k)` be the least
eigenvalue of `M(k)`, `m = E(0)` the mass gap and `u = E(π, …, π)`.

On the torus of side `L` let `Z_j` be the energies of the band above the vacuum, with
multiplicity, and let `ν` be the sum of the distributions of the eigenvalues of `M(k)` under
Lebesgue measure on a momentum cube (`blochEnergyMeasure`). Then, for `z < u`,

    (2π / L)^D #{j : Z_j ≤ z} → ν((-∞, z])    as L → ∞,

and the limit at `z = m + r²` is asymptotic to `V r^D` as `r → 0`. Here `V = blochEdgeVolume E` is
the volume of the ellipsoid `{v : ½ ∂²E(0)[v, v] ≤ 1}`.

## Main results

* `LGT.YangMills.exists_glueball_edge_count`.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The number of glueball energies near the mass.** Let `N ≥ 3`, `D ≥ 2` and `0 < |x| ≤ x₀ a`,
with `x > 0` if `N = 3`. Let `Z i` be the energies of the band above the vacuum on the torus of side
`i + 5`, with multiplicity, and `w i = (2π / (i + 5))^D`. For `z < E(π, …, π)`, the weighted number
`w i · #{j : Z i j ≤ z}` converges to the integrated density of states at `z`. At `z = m + r²`,
`m = E(0)` the mass gap, the limit divided by `r^D` tends to `blochEdgeVolume E > 0` as `r → 0`. -/
theorem exists_glueball_edge_count {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → (N = 3 → 0 < x) → |x| ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
          (fundamentalCasimir (Fin N)) a (-(x : ℂ)) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ)
          (F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a |x| K g (blochConstant K D) M ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin N))) (g / 4)) ∧
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ m < u ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧
          (∀ z ∈ S, z = 0 ∨ (∃ k i, (F k i : ℂ) = z) ∨
            ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin N) + g / 2) ≤ e) ∧
          (blochEnergyMeasure F).restrict (Set.Iio u) ≪ volume ∧
          0 < blochEdgeVolume E ∧
          ∃ (d' : ℕ → ℕ) (Y : ∀ i, Fin (d' i + 1) → ℝ),
            (∀ i, hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a |x| K g (Y i)) ∧
            let w := fun i : ℕ ↦ (2 * Real.pi / ((i + 5 : ℕ) : ℝ)) ^ D
            let Z := fun i (j : Fin (d' i)) ↦ Y i j.succ - Y i 0
            let ν := blochEnergyMeasure F
            IsEnergyMeasureLimit w Z ν ∧
            (∀ z, z < u → Tendsto (fun i ↦ w i * {j | Z i j ≤ z}.ncard) atTop
              (𝓝 (ν.real (Set.Iic z)))) ∧
            Tendsto (fun r : ℝ ↦ (limUnder atTop
              (fun i ↦ w i * {j | Z i j ≤ m + r ^ 2}.ncard)) / r ^ D)
              (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_edge hN μ R hT hD
  let c := fundamentalCasimir (Fin N)
  have hc : 0 < c := fundamentalCasimir_pos
  let y := g / 2 / (K * (4 * c + g + 1))
  refine ⟨b, C, o, hb, hR, min x₀ (min (2 * c / K) y), K, g, by unfold y; positivity,
    hK, hg, fun {a x} ha hx hx' hxa ↦ ?_⟩
  simp only [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxa
  obtain ⟨hs, M, E, F, hM, ht, hbd, hF, h, h₀, hmu, hlow, hI, hsp, hout, hac, hvol, hlim⟩ :=
    H ha hx hx' hxa.1
  have he (i : ℕ) : ∃ (m : ℕ) (Y : Fin (m + 1) → ℝ),
      hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a |x| K g Y := by
    obtain ⟨m, Ψ, Y, Φ, t, hb'⟩ := ht (i + 5) (by omega)
    refine ⟨m, Y, Ψ, Φ, t, hb', fun j ↦ ?_⟩
    have hK₂ : K * |x| ≤ 2 * a * c := by
      rw [mul_comm, ← le_div_iff₀ hK, mul_right_comm (2 : ℝ) a, mul_div_right_comm]
      exact hxa.2.1
    have hs' : |x| * (K * (4 * c + g + 1)) ≤ g / 2 * a := by
      rw [← le_div_iff₀ (by positivity), mul_div_right_comm]
      exact hxa.2.2
    have heq : (1 - K * (|x| / a)) * (a * (4 * fundamentalCasimir (Fin N) + g)) =
        (a - K * |x|) * (4 * fundamentalCasimir (Fin N) + g) := by field_simp
    rw [heq]
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hb'.energy j.succ (Fin.succ_ne_zero _))
    constructor <;> linarith only [hs', hK₂, h₁, h₂]
  choose d' Y hY using he
  have hl : IsEnergyMeasureLimit (m := d')
      (fun i ↦ (2 * Real.pi / ((i + 5 : ℕ) : ℝ)) ^ D)
      (fun i j ↦ Y i j.succ - Y i 0) (blochEnergyMeasure F) :=
    hM.isEnergyMeasureLimit_of_lists hF (tendsto_add_atTop_nat 5) (fun _ ↦ by omega) hY
  exact ⟨hs, M, E, F, hM, hbd, hF, h, h₀, hmu, hlow, hI, hsp, hout, hac, hvol,
    d', Y, hY, hl, fun _ hz ↦ hl.count_le hac hz, hl.tendsto_count_edge hac hmu hlim⟩

end LGT.YangMills
