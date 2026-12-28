/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallCrossing

/-!
# Wall profiles on both sides of the transition

The origin of the chemical potential is the size-independent `quarkOnset` of
`LGTLean.Examples.QuarkMatterOnsetRing`. The hypotheses on the hopping, the
repulsion and the circumference are as in `LGT.YangMills.exists_wall_spectrum`.
The conclusion also covers the interval between the two plateaus.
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

/-- Chemical potential at interpolation parameter `u`. -/
def wallPotential (N : ℕ) (μ₀ W u : ℝ) : ℝ := μ₀ + (1 / 2 + u) * W / N

/-- The two plateaus and the transition between them. The estimates hold for one
choice of link basis for all circumferences and couplings. The two profiles in
`HasWallPair` continue through the crossing without changing the basis. -/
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
  rw [decide_eq_false (by linarith : ¬ W < (1/2+0)*W)] at h₀
  rw [decide_eq_true (by linarith : W < (1/2+1)*W)] at h₁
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
        (specialUnitaryHom_mem_unitaryGroup (n := Fin N))).unitary hT hb.casimir_eq j hψ
  · intro u y
    simp only [Function.comp_apply, d, latticeEnergy_sub, wallPotential]
    ring

end LGT.YangMills
