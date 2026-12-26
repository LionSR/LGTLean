/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BaryonOnset

/-!
# The density of quark matter in `SU(N)` at strong coupling

The model is that of `LGTLean/Examples/BaryonOnset.lean`: `SU(N)`, `N ≥ 2`, with staggered quarks of
mass `M` on the torus with the vertices `V`, without truncation of the links, `δ = 160 e N d θ` with
`δ ≤ σ = a C_F` and `δ < M`. `E(N₀)` is the lowest energy of the gauge-invariant states with `N₀`
quarks, and the chemical potential `μ` changes it to `E(N₀) - μ N₀`.

* For `|μ| < M - δ` the number `N₀ = N |V|/2` is the only minimum: the density of the quarks is
  exactly `N/2` for each vertex (`LGT.YangMills.quarkEnergy_half_lt`).
* For `μ > M + δ` the number `N₀ = N |V|` is the only minimum: the density is exactly `N`
  (`LGT.YangMills.quarkEnergy_filled_lt`).
* For `B` baryons above half filling, `N B (M - δ) ≤ E(B) - E(0)`, for every `B` and every size of
  the lattice; for the largest number `B = |V|/2` also `E(B) - E(0) ≤ N B (M + δ)`
  (`LGT.YangMills.mul_le_baryonEnergy_sub`, `LGT.YangMills.baryonEnergy_sub_le`).

So the density changes by `N/2` for each vertex in a window of the width `2 δ` around `μ = M`. How
it changes there is not decided here.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

variable {L d : ℕ} [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] {n : Type u} [Fintype n]
  [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial n]
  {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {a₀ M θ s : ℝ} {m : (Fin d → ZMod L) → ℝ}
  {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
  {t : (Fin d → ZMod L) × Fin d → ℂ}

include hT in
/-- The eigenbasis of the electric energy of a link of `SU(N)`. -/
theorem exists_isLinkBasis_specialUnitary : ∃ (κ : Type u)
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ),
    IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n) := by
  obtain ⟨κ, b, ev, o, h1, h2, h3, h4, h5⟩ := exists_vacuum_eigenbasis.{u} μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup (hasLinkGap_specialUnitary hT)
    hT
  exact ⟨κ, b, ev, o, h1, h2, h4, h3, h5,
    finite_setOf_casimir_le continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT h2⟩

variable (hd : 1 ≤ d) (hθ : 0 < θ) (hm : IsStaggeredMass L d M m)
  (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
  (hσ : 160 * Real.exp 1 * Fintype.card n * d * θ ≤ a₀ * fundamentalCasimir n)
  (hM : 160 * Real.exp 1 * Fintype.card n * d * θ < M)

include hd hθ hm hβ ht hσ hM

/-- The states with half filling contain the ground state. -/
theorem quarkEnergy_half {N₀ : ℕ} (hN₀ : 2 * N₀ = Fintype.card n * Fintype.card (Fin d → ZMod L)) :
    numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₀ ≠ ⊥ ∧
    quarkEnergy hT μ a₀ m β t N₀ = minMaxValue (fun _ ↦ basis n) μ
      (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t (fun _ ↦ a₀) m)
      (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
        0 := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hK := isWeaklyCoupled_torus hT hd hθ hβ ht hσ fun x ↦ (hm.abs_eq x).symm ▸ hM.le
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis_specialUnitary hT μ
  have h1 : N₀ = vacuumNumber n m := by
    have := hm.two_mul_vacuumNumber (n := n) hM0 hd
    omega
  obtain ⟨h2, h3⟩ := minMaxValueOn_numberSector hb hK
  rw [h1]
  refine ⟨h2, ?_⟩
  rw [quarkEnergy, (hK.minMaxValue_gap μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT).1, minMaxValue, minMaxValue,
    rayleighBounds_eq _ μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      hb.haarInner_eq, rayleighBounds_eq _ μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hb.haarInner_eq]
  exact h3

/-- **Half filling is the only minimum for `|μ| < M - δ`**: the density is exactly `N/2`. -/
theorem quarkEnergy_half_lt {N₀ N₁ : ℕ}
    (hN₀ : 2 * N₀ = Fintype.card n * Fintype.card (Fin d → ZMod L)) (hN₁ : N₁ ≠ N₀)
    (hne : numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₁ ≠ ⊥)
    (hs : |s| < M - 160 * Real.exp 1 * Fintype.card n * d * θ) :
    quarkEnergy hT μ a₀ m β t N₀ - s * N₀ < quarkEnergy hT μ a₀ m β t N₁ - s * N₁ := by
  have h1 := add_mul_abs_le_quarkEnergy hT μ hd hθ hm hβ ht hσ hM hne
  rw [← (quarkEnergy_half hT μ hd hθ hm hβ ht hσ hM hN₀).2] at h1
  have h2 : (Fintype.card n * Fintype.card (Fin d → ZMod L) / 2 : ℝ) = N₀ := by
    have : (2 * N₀ : ℝ) = Fintype.card n * Fintype.card (Fin d → ZMod L) := by exact_mod_cast hN₀
    linarith
  rw [h2] at h1
  have h3 : 0 < |(N₁ : ℝ) - N₀| := abs_pos.2 (sub_ne_zero.2 (Nat.cast_injective.ne hN₁))
  have h4 := (le_abs_self _).trans (abs_mul s ((N₁ : ℝ) - N₀)).le
  have h5 := mul_lt_mul_of_pos_right hs h3
  linarith

omit hm hM in
/-- The filled lattice minimizes `E(N₀) - s N₀`, if `m_v - s ≤ -δ` for all vertices. -/
theorem quarkEnergy_filled_eq (hs : ∀ x, m x - s ≤ -(160 * Real.exp 1 * Fintype.card n * d * θ)) :
    numberSector (specialUnitaryHom n) (hypercubicTorus L d) m
        (Fintype.card n * Fintype.card (Fin d → ZMod L)) ≠ ⊥ ∧
    quarkEnergy hT μ a₀ m β t (Fintype.card n * Fintype.card (Fin d → ZMod L)) =
      minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) fun x ↦ m x - s) ⊤ 0 +
        s * (Fintype.card n * Fintype.card (Fin d → ZMod L)) ∧
    ∀ N₀, numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₀ ≠ ⊥ →
      minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) fun x ↦ m x - s) ⊤ 0 + s * N₀ ≤ quarkEnergy hT μ a₀ m β t N₀ := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < 160 * Real.exp 1 * Fintype.card n * d * θ := by positivity
  have hdet : ∀ g, (specialUnitaryHom n g).det = 1 := fun g ↦
    (mem_specialUnitaryGroup_iff.1 g.property).2
  have hK := isWeaklyCoupled_torus (m := fun x ↦ m x - s) hT hd hθ hβ ht hσ fun x ↦ by
    have := neg_le_abs (m x - s)
    linarith [hs x]
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis_specialUnitary hT μ
  have hfull : (vacuumNumber n fun x ↦ m x - s) =
      Fintype.card n * Fintype.card (Fin d → ZMod L) := by
    rw [vacuumNumber_eq_mul, Finset.filter_true_of_mem fun x _ ↦ by linarith [hs x],
      Finset.card_univ]
  obtain ⟨h1, h2⟩ := minMaxValueOn_numberSector hb hK
  rw [numberSector_congr hdet _ m, hfull] at h1 h2
  have hval : ∀ H L', minMaxValue (fun _ : Fin d → ZMod L ↦ basis n) μ H L' 0 =
      minMaxValueOn (productBasis (fun _ ↦ basis n) fun _ : (Fin d → ZMod L) × Fin d ↦ b)
        H L' 0 := fun H L' ↦ by
    rw [minMaxValue, rayleighBounds_eq _ μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hb.haarInner_eq]
    rfl
  have hbdd := fun L' ↦ bddBelow_minMaxBoundsOn_massiveHamiltonian hb hK (fun x ↦ m x - s) L' 0
  have h3 : ∀ N₀, numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₀ ≠ ⊥ →
      quarkEnergy hT μ a₀ m β t N₀ = _ := fun N₀ hne ↦
    (hval _ _).trans (minMaxValueOn_numberSector_sub s hne (hbdd _))
  refine ⟨h1, ?_, fun N₀ hne ↦ ?_⟩
  · rw [h3 _ h1, h2, hval]
    push_cast
    rfl
  · rw [h3 _ hne, hval]
    obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact add_le_add_left (csInf_le_csInf (hbdd _) (minMaxBoundsOn_nonempty
      ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀) (finrank_span_singleton hΦ₀0))
        (minMaxBoundsOn_mono le_top)) _

/-- **The filled lattice is the only minimum for `μ > M + δ`**: the density is exactly `N`. -/
theorem quarkEnergy_filled_lt {N₁ : ℕ}
    (hN₁ : N₁ < Fintype.card n * Fintype.card (Fin d → ZMod L))
    (hne : numberSector (specialUnitaryHom n) (hypercubicTorus L d) m N₁ ≠ ⊥)
    (hs : M + 160 * Real.exp 1 * Fintype.card n * d * θ < s) :
    quarkEnergy hT μ a₀ m β t (Fintype.card n * Fintype.card (Fin d → ZMod L)) -
        s * (Fintype.card n * Fintype.card (Fin d → ZMod L)) <
      quarkEnergy hT μ a₀ m β t N₁ - s * N₁ := by
  obtain ⟨-, h1, h2⟩ := quarkEnergy_filled_eq hT μ
    (s := M + 160 * Real.exp 1 * Fintype.card n * d * θ) hd hθ hβ ht hσ (m := m) fun x ↦ by
      have := le_abs_self (m x)
      rw [hm.abs_eq] at this
      linarith
  have h3 := h2 N₁ hne
  have h4 : (N₁ : ℝ) < Fintype.card n * Fintype.card (Fin d → ZMod L) := by exact_mod_cast hN₁
  have h5 := mul_lt_mul_of_pos_right hs (sub_pos.2 h4)
  linarith

/-- **The energy of `B` baryons above half filling is at least `N B (M - δ)`**, for every `B` and
every size of the lattice. -/
theorem mul_le_baryonEnergy_sub {N₀ B : ℕ}
    (hN₀ : 2 * N₀ = Fintype.card n * Fintype.card (Fin d → ZMod L))
    (hne : numberSector (specialUnitaryHom n) (hypercubicTorus L d) m
      (N₀ + Fintype.card n * B) ≠ ⊥) :
    Fintype.card n * B * (M - 160 * Real.exp 1 * Fintype.card n * d * θ) ≤
      quarkEnergy hT μ a₀ m β t (N₀ + Fintype.card n * B) - quarkEnergy hT μ a₀ m β t N₀ := by
  have h1 := add_mul_abs_le_quarkEnergy hT μ hd hθ hm hβ ht hσ hM hne
  rw [← (quarkEnergy_half hT μ hd hθ hm hβ ht hσ hM hN₀).2] at h1
  have h2 : (2 * N₀ : ℝ) = Fintype.card n * Fintype.card (Fin d → ZMod L) := by exact_mod_cast hN₀
  have h3 : |((N₀ + Fintype.card n * B : ℕ) : ℝ) -
      Fintype.card n * Fintype.card (Fin d → ZMod L) / 2| = Fintype.card n * B := by
    rw [← h2]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  rw [h3] at h1
  linarith

/-- **The largest number of baryons**, `B = |V|/2`: the energy is at most `N B (M + δ)`. -/
theorem baryonEnergy_sub_le {N₀ B : ℕ}
    (hN₀ : 2 * N₀ = Fintype.card n * Fintype.card (Fin d → ZMod L))
    (hB : 2 * B = Fintype.card (Fin d → ZMod L)) :
    quarkEnergy hT μ a₀ m β t (N₀ + Fintype.card n * B) - quarkEnergy hT μ a₀ m β t N₀ ≤
      Fintype.card n * B * (M + 160 * Real.exp 1 * Fintype.card n * d * θ) := by
  have h1 := (quarkEnergy_filled_le hT μ hd hθ hm hβ ht hσ hM).2
  rw [← (quarkEnergy_half hT μ hd hθ hm hβ ht hσ hM hN₀).2] at h1
  have h2 : N₀ + Fintype.card n * B = Fintype.card n * Fintype.card (Fin d → ZMod L) := by
    have h3 : 2 * N₀ = 2 * (Fintype.card n * B) := by rw [hN₀, ← hB]; ring
    rw [← hB]
    linarith
  have h4 : (Fintype.card (Fin d → ZMod L) : ℝ) = 2 * B := by exact_mod_cast hB.symm
  rw [h2]
  rw [h4] at h1
  refine sub_le_iff_le_add'.2 (h1.trans (le_of_eq ?_))
  ring

end YangMills

end LGT

end
