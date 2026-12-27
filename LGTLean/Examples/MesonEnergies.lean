/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonFlatBand

/-!
# The energies of the mesons on large tori

The setting is that of `LGTLean/Examples/MesonFlatBand.lean`, with the mass `m` of the mesons,
`ε = 2 M + a C_F` and the hopping amplitudes of the absolute value `θ`. The energies of one meson,
measured from the ground state, fill the interval `[m, m + 4 D θ² / ε]` on large tori up to the
error `K θ³ / a²` of the second order (`LGT.YangMills.exists_meson_energies`):

* every energy of the band is within `K θ³ / a²` of the interval;
* for every `λ` in the interval there is an energy of the band within
  `K θ³ / a² + 4 π D θ² / (ε L)` of `λ`.

Both hold for every torus, with the same `K`. So the limit points, for `L → ∞`, of the energies in
the band are within `K θ³ / a²` of the interval, and every point of the interval is within
`K θ³ / a²` of a limit point. This is a statement on finite volumes: no Hamiltonian of the infinite
lattice is constructed here.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

/-- The energies of the band that is not flat are at most `4 D s`. -/
theorem starEnergy_le {L D : ℕ} [NeZero L] {s : ℝ} (hs : 0 ≤ s) (k : Fin D → ZMod L) :
    starEnergy s k ≤ 4 * D * s := by
  have h1 : ∑ μ, (2 + 2 * Real.cos (2 * Real.pi * ((k μ).val / L))) ≤ ∑ _ : Fin D, (4 : ℝ) :=
    Finset.sum_le_sum fun μ _ ↦ by linarith [Real.cos_le_one (2 * Real.pi * ((k μ).val / L))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc _ ≤ s * (D * 4) := mul_le_mul_of_nonneg_left h1 hs
    _ = _ := by ring

/-- **The energies `s ∑_μ (2 + 2 cos (2 π k_μ / L))` fill the interval `[0, 4 D s]`** up to
`4 π D s / L`. -/
theorem exists_abs_starEnergy_sub_le {L D : ℕ} [NeZero L] {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (hy' : y ≤ 4 * D * s) : ∃ k : Fin D → ZMod L, |starEnergy s k - y| ≤
      4 * Real.pi * D * s / L := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hπ := Real.pi_pos
  rcases (show 0 ≤ (D : ℝ) * s by positivity).eq_or_lt with h0 | h0
  · refine ⟨0, ?_⟩
    have h1 := starEnergy_nonneg hs (0 : Fin D → ZMod L)
    have h2 := starEnergy_le hs (0 : Fin D → ZMod L)
    have h3 : starEnergy s (0 : Fin D → ZMod L) - y = 0 := by linarith
    rw [h3, abs_zero]
    positivity
  set c : ℝ := y / (2 * (D * s)) - 1 with hc
  have hc1 : -1 ≤ c := by
    have : 0 ≤ y / (2 * (D * s)) := by positivity
    linarith
  have hc2 : c ≤ 1 := by
    have : y / (2 * (D * s)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  set φ := Real.arccos c with hφ
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg c
  set n : ℕ := ⌊φ * L / (2 * Real.pi)⌋₊ with hn
  have hn1 : (n : ℝ) ≤ φ * L / (2 * Real.pi) := Nat.floor_le (by positivity)
  have hn2 : φ * L / (2 * Real.pi) < n + 1 := Nat.lt_floor_add_one _
  have hnL : n < L := by
    have h1 : φ * L / (2 * Real.pi) < L := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.arccos_le_pi c]
    exact_mod_cast hn1.trans_lt h1
  refine ⟨fun _ ↦ (n : ZMod L), ?_⟩
  have hv : ((n : ZMod L).val : ℝ) = n := by rw [ZMod.val_natCast_of_lt hnL]
  have hd : |2 * Real.pi * ((n : ℝ) / L) - φ| ≤ 2 * Real.pi / L := by
    rw [le_div_iff₀ (by positivity)] at hn1
    rw [div_lt_iff₀ (by positivity)] at hn2
    have h1 : 2 * Real.pi * ((n : ℝ) / L) - φ = (n * (2 * Real.pi) - φ * L) / L := by
      field_simp
    rw [h1, abs_div, abs_of_pos hL]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hL.le <;> linarith
  have h2 : starEnergy s (fun _ : Fin D ↦ (n : ZMod L)) - y =
      2 * (D * s) * (Real.cos (2 * Real.pi * ((n : ℝ) / L)) - Real.cos φ) := by
    rw [starEnergy, hφ, Real.cos_arccos hc1 hc2, hc]
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : 2 * (D * s) * (y / (2 * (D * s))) = y := mul_div_cancel₀ _ (by positivity)
    linear_combination h3
  rw [h2, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 2 * (D * s) * (2 * Real.pi / L) :=
        mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans hd) (by positivity)
    _ = _ := by ring

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-- **The energies of one meson on large tori.** The setting is that of
`LGT.YangMills.exists_meson_flat_band`, with the mass `m` of `LGT.YangMills.mesonMass` and
`ε = 2 M + a C_F`. There is an isolated band of `D L^D` mesons above the simple ground state, with
the energy `E_0`, and

* every energy of the band is in `[E_0 + m - K θ³ / a², E_0 + m + 4 D θ² / ε + K θ³ / a²]`;
* for every `λ ∈ [m, m + 4 D θ² / ε]` one of them is within `K θ³ / a² + 4 π D θ² / (ε L)` of
  `E_0 + λ`.

`K` does not depend on the period `L`. All other gauge-invariant states with `N L^D / 2` quarks have
at least the energy `E_0 + ε + g a`. -/
theorem exists_meson_energies {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) (D : ℕ) [NeZero D] {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ} (hB : 0 < B) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
        ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {m : (Fin D → ZMod L) → ℝ}
          {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ} {Q : ℕ},
        0 < a → 0 < θ → θ ≤ x₀ * a → IsStaggeredMass L D (ρ * a) m →
        (∀ p, ‖β p‖ ≤ B * (θ ^ 2 / a)) → (∀ e, ‖t e‖ = θ) →
        2 * Q = N * Fintype.card (Fin D → ZMod L) →
        ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ)
          (Φ : (Fin D → ZMod L) × Fin D →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (e : (Fin D → ZMod L) × Fin D → ℝ),
          IsIsolatedBand (physicalSubspace b (basis (Fin N)) (hypercubicTorus L D)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
                numberSubspace κ (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)
                  (Finset.card : Finset (Fin N) → ℕ) Q)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ
            (Matrix.diagonal fun i ↦ (e i : ℂ)) (E 0 + bareMesonMass N ρ a + g * a) ∧
          (∀ i, E 0 + mesonMass N D ρ a θ - K * (θ ^ 3 / a ^ 2) ≤ e i ∧
            e i ≤ E 0 + mesonMass N D ρ a θ + 4 * D * (θ ^ 2 / bareMesonMass N ρ a) +
              K * (θ ^ 3 / a ^ 2)) ∧
          ∀ y, mesonMass N D ρ a θ ≤ y →
            y ≤ mesonMass N D ρ a θ + 4 * D * (θ ^ 2 / bareMesonMass N ρ a) →
              ∃ i, |e i - (E 0 + y)| ≤ K * (θ ^ 3 / a ^ 2) +
                4 * Real.pi * D * (θ ^ 2 / bareMesonMass N ρ a) / L := by
  obtain ⟨κ, b, ev, o, hb, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_meson_flat_band hN μ hT D hρ hρ' hB
  refine ⟨κ, b, ev, o, hb, x₀, K, g, hx₀, hK, hg, ?_⟩
  intro L _ hL r a θ m β t Q ha hθ hle hm hβ ht hQ
  obtain ⟨Ψ, E, Φ, e, hI, -, he⟩ := H hL r ha hθ hle hm hβ ht hQ
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hs : 0 ≤ θ ^ 2 / bareMesonMass N ρ a := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    have h1 : 0 < bareMesonMass N ρ a :=
      add_pos (by positivity) (mul_pos ha fundamentalCasimir_pos)
    positivity
  refine ⟨Ψ, E, Φ, e, hI, fun ⟨k, ν⟩ ↦ ?_, fun y hy hy' ↦ ?_⟩
  · have h1 := abs_le.1 (he k ν)
    have h2 := starEnergy_nonneg hs k
    have h3 := starEnergy_le hs k
    split_ifs at h1 <;> constructor <;> linarith
  · obtain ⟨k, hk⟩ := exists_abs_starEnergy_sub_le (L := L) hs (sub_nonneg.2 hy)
      (by linarith : y - mesonMass N D ρ a θ ≤ _)
    have h1 := he k 0
    rw [ite_eq_left rfl] at h1
    refine ⟨(k, 0), ?_⟩
    calc _ = |(e (k, 0) - (E 0 + mesonMass N D ρ a θ + starEnergy (θ ^ 2 / bareMesonMass N ρ a) k))
          + (starEnergy (θ ^ 2 / bareMesonMass N ρ a) k - (y - mesonMass N D ρ a θ))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 hk)

end YangMills

end LGT

end
