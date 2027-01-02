/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallCrossing

/-!
# The states with one wall for all chemical potentials between the two regimes

Consider `SU(N)`, `N ≥ 3`, with staggered quarks of mass `±M` on the ring `ℤ/L`, `L ≡ 2` modulo
`4`, at strong coupling: hopping amplitudes of modulus `τ`, invariant under translation by two
sites, electric energy `a₀ C_F` of a flux line. Let `W > 0` be the repulsion of two neighbouring
filled vertices of positive mass, of order `τ⁴`, and let `h = N (μ - μ₀)` for the chemical
potential `μ`, where `μ₀` is the threshold `LGT.YangMills.quarkOnset`, independent of `L`, at
which a single vertex of positive mass is filled.

For a given tolerance `ε < 1/2` and `0 < η ≤ 1/2` there is a smallness constant `x`, independent
of the ring and of the couplings, such that for `τ ≤ x min (a₀ C_F, M)`,
`τ⁵ / min (a₀ C_F, M)⁴ ≤ xW` and `8 L e^{-L/4} ≤ εη`:

* for `ηW ≤ h ≤ (1 - η) W` and for `(1 + η) W ≤ h ≤ (2 - η) W` the `L/2` lowest states are
  described by the position of an empty and of a full wall, respectively
  (`LGT.YangMills.HasResolvedWall`);
* for `W/2 ≤ h ≤ 3W/2` the two families of `L/2` states together are separated from the other
  states, and their minima cross once, near `h = W` (`LGT.YangMills.HasWallPair`).

Here a wall is a pair of neighbouring vertices of positive mass that are both empty or both full,
in a filling which alternates elsewhere.

## Main definitions

* `LGT.YangMills.wallPotential`: the chemical potential `μ₀ + (1/2 + u) W/N`.

## Main results

* `LGT.YangMills.exists_resolved_wall`: the theorem.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT.YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  (hT : IsColourBasis T) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The chemical potential `μ₀ + (1/2 + u) W/N`, for which `N (μ - μ₀) = (1/2 + u) W`. The
interval `0 ≤ u ≤ 1` corresponds to `W/2 ≤ N (μ - μ₀) ≤ 3W/2`. -/
def wallPotential (N : ℕ) (μ₀ W u : ℝ) : ℝ := μ₀ + (1 / 2 + u) * W / N

/-- **The states with one wall on a ring.** Let `N ≥ 3`, `0 < ε < 1/2` and `0 < η ≤ 1/2`. There
are a basis of the link states and a constant `x > 0` such that for all couplings with
`τ ≤ x min (a₀ C_F, M)` and `τ⁵ / min (a₀ C_F, M)⁴ ≤ xW`, all `L > 4`, `L ≡ 2` modulo `4`, with
`8 L e^{-L/4} ≤ εη`, staggered masses `±M`, and hopping amplitudes of modulus `τ` invariant under
translation by two sites: with `h = N (μ - μ₀)`, the low states satisfy `HasResolvedWall` with gap
`g = min (h, W - h)` for `h < W` and `g = min (h - W, 2W - h)` for `h > W`, whenever `g ≥ ηW`; and
they satisfy `HasWallPair` on the interval `W/2 ≤ h ≤ 3W/2`. -/
theorem exists_resolved_wall (hN : 3 ≤ N) {ε η : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N))))
      (ev : κ → ℝ) (o : κ) (x : ℝ), IsQuarkLinkBasis μ T b ev o ∧ 0 < x ∧
      ∀ {a₀ M τ W : ℝ}, 0 < a₀ → 0 < M → 0 < τ →
      τ ≤ x * min (a₀ * fundamentalCasimir (Fin N)) M →
      W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
      τ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x * W →
      ∀ {L : ℕ} [NeZero L], 4 < L → L % 4 = 2 →
        8 * L * Real.exp (-(L / 4)) ≤ ε * η →
      ∀ (r : (Fin 1 → ZMod L) ↪ ℕ) {m : (Fin 1 → ZMod L) → ℝ}
        (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ},
      IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      let K := (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      let A := (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i)
      let d := fun μ' : ℝ ↦
        (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - μ') * S.card)
      let μ₀ := quarkOnset hN hT μ a₀ M τ
      0 < W ∧ ∃ s : (Fin 1 → ZMod L) → Bool, (∀ v, m v = if s v then -M else M) ∧
        Fintype.card {v // s v = false} = L / 2 ∧
        (∀ {μ' h g : ℝ}, h = N * (μ' - μ₀) → η * W ≤ g →
          (h < W ∧ g = min h (W - h) ∨ W < h ∧ g = min (h - W) (2 * W - h)) →
          ∃ (Q : ℕ) (E₀ : ℝ), (h < W → 4 * Q + 2 * N = 3 * N * L) ∧
            (W < h → 4 * Q = 3 * N * L + 2 * N) ∧
            HasResolvedWall s (fun v ↦ v + fun _ ↦ 2) (decide (W < h)) Q g ε E₀ K (d μ') A) ∧
        ∃ (Q : ℕ) (c : ℝ), HasWallPair s (fun v ↦ v + fun _ ↦ 2) L N Q W ε c K
          (d ∘ wallPotential N μ₀ W) A := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, w, κ₀, hq, hκ₀, hon⟩ := exists_quarkOnset_eq hN hT μ
  obtain ⟨x₀, hx, H⟩ := hq.exists_resolved_ring hN hT hε hε' hη
  have hK : 0 < couplingConstant N 1 4 := lt_of_lt_of_le (by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity) (le_couplingConstant (by norm_num))
  let x := min x₀ (1 / (1600 * couplingConstant N 1 4))
  have hx' : 0 < x := by unfold x; positivity
  refine ⟨κ, b, ev, o, x, hq, hx', ?_⟩
  intro a₀ M τ W ha₀ hM hτ ht hW hs L _ hL ho hsize r m β t hm ht' htr K A d μ₀
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hΔ : 0 < min (a₀ * fundamentalCasimir (Fin N)) M := lt_min (mul_pos ha₀ hC) hM
  have hW0 : 0 < W := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hs) hx'.le
  obtain ⟨s, hmod⟩ := hκ₀ hL r (β := β) ha₀ hM hτ hm ht' le_rfl
    (ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le))
  have H' := fun {μ' h g : ℝ} (hh : h = N * (μ' - μ₀)) (hg : η * W ≤ g)
      (hw : h < W ∧ g = min h (W - h) ∨ W < h ∧ g = min (h - W) (2 * W - h)) ↦
    H hL ho hsize r ha₀ hM hτ
      (ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le)) hmod htr
      (μ' := μ') (h := h) (by rwa [← hon]) hW
      (hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hW0.le)) hg hw
  have hηW : η * W ≤ W / 2 := by linarith [mul_le_mul_of_nonneg_right hη' hW0.le]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have he : ∀ u, (1 / 2 + u) * W = N * (wallPotential N μ₀ W u - μ₀) := by
    intro u
    unfold wallPotential
    field_simp
    ring
  obtain ⟨hcard, Q, e, hQ, -, h₀⟩ := H' (he 0) hηW (.inl
    ⟨by linarith, by rw [min_def]; split <;> linarith⟩)
  obtain ⟨-, Q', f, -, hQ', h₁⟩ := H' (he 1) hηW (.inr
    ⟨by linarith, by rw [min_def]; split <;> linarith⟩)
  rw [decide_eq_false (by linarith : ¬ W < (1 / 2 + 0) * W)] at h₀
  rw [decide_eq_true (by linarith : W < (1 / 2 + 1) * W)] at h₁
  refine ⟨hW0, s, hmod.mass_eq, hcard, fun a b c ↦ (H' a b c).2, Q, ?_⟩
  have : Nonempty {v // s v = false} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, hb, -⟩ := hq
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hC.le.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := (Fin 1 → ZMod L) × Fin 1)
    (V := Fin 1 → ZMod L) (m := Finset (Fin N)) hb.finite
  apply HasResolvedWall.crossing (by omega) hW0 (hQ (by linarith)) (hQ' (by linarith))
    hfin MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) _ _ h₀ h₁
  · intro j ψ hψ
    exact MatterLattice.cut_energyBox_mem_physicalSubspace
      (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
      (MatterLattice.isFermionMatter_fock_lattice (V := Fin 1 → ZMod L)
        (specialUnitaryHom_mem (n := Fin N))).unitary hT hb.casimir_eq j hψ
  · intro u y
    simp only [Function.comp_apply, d, latticeEnergy_sub, wallPotential]
    ring

end LGT.YangMills
