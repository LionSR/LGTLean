/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.QuarkNumbers

/-!
# Exact charge selection for the closed Hamiltonian

At the crossing, two sectors differing by one baryon attain the same minimum.
No third sector can compete in the interval under consideration. The estimate
on the common complement also counts the levels in the central subinterval.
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

attribute [local instance high] LinearOrder.toDecidableEq

private theorem wall_line {a b μ₀ W c t : ℝ} {Q N : ℕ}
    (h : a - wallPotential N μ₀ W c * Q = b + (c - t) * (-(W / N) * Q)) (u : ℝ) :
    a - wallPotential N μ₀ W u * Q = b + (u - t) * (-(W / N) * Q) := by
  unfold wallPotential at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- The two nonempty quark sectors, the affine difference of their exact energies
and the spectral estimate for the closed operator, throughout the interval. -/
def HasWallSpectrum [μ.IsOpenPosMeasure] {L : ℕ} [NeZero L] [Fact (1 < L)]
    [LinearOrder (Fin 1 → ZMod L)] (a₀ : ℝ) (m : (Fin 1 → ZMod L) → ℝ)
    (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
    (t : (Fin 1 → ZMod L) × Fin 1 → ℂ) (Q : ℕ) (μ₀ W ε c : ℝ) : Prop :=
    let F := fun (n : ℕ) (u : ℝ) ↦ quarkEnergy hT μ a₀ m β t n - wallPotential N μ₀ W u * n
    numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m Q ≠ ⊥ ∧
    numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m (Q + N) ≠ ⊥ ∧
    ∀ u, 0 ≤ u → u ≤ 1 →
      let μ' := wallPotential N μ₀ W u
      let g := min (F Q u) (F (Q + N) u)
      F Q u - F (Q + N) u = (u - c) * W ∧
        HasLowEigenspace (closedOperator (fun _ : Fin 1 → ZMod L ↦ basis (Fin N)) μ
            continuous_specialUnitaryHom
            (massiveHamiltonian (Λ := hypercubicTorus L 1) hT β (hypercubicSquares L 1) t
              (fun _ ↦ a₀) fun x ↦ m x - μ')
            (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L 1) hT β
              (hypercubicSquares L 1) t (fun _ ↦ a₀) fun x ↦ m x - μ')) L g
          (ε * (W / 2) + |(u - c) * W|) ((1 / 4 - ε) * W) ∧
        ∀ n : ℕ, n ≠ Q → n ≠ Q + N →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m n ≠ ⊥ →
          g + (1 / 4 - ε) * W ≤ F n u

/-- At every chemical potential in the interval the sector minima cross with
exact slope difference `W`. All other quark numbers cost at least `(1/4-ε)W`
above the lower minimum. On the central quarter the width bound is smaller
than this threshold by at least `W/32` when `ε < 1/32`. -/
theorem HasWallPair.spectrum
    [μ.IsOpenPosMeasure] [Nontrivial (Fin N)]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {L : ℕ} [NeZero L] [Fact (1 < L)]
    (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
    {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
    {t : (Fin 1 → ZMod L) × Fin 1 → ℂ} (ha₀ : 0 < a₀)
    {s : (Fin 1 → ZMod L) → Bool} {Q : ℕ} {W ε c μ₀ : ℝ}
    (hL : 2 * Fintype.card {v // s v = false} = L)
    (hW : 0 < W) (hε : ε < 1 / 4)
    (h : letI : DecidableEq (Fin 1 → ZMod L) := Fintype.decidablePiFintype
      HasWallPair s (fun v ↦ v + fun _ ↦ 2) L N Q W ε c
        (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
        ((fun μ' : ℝ ↦ (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - μ') * S.card))
          ∘ wallPotential N μ₀ W)
        (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i)) :
    letI := rankOrder r
    HasWallSpectrum hT μ a₀ m β t Q μ₀ W ε c := by
  let _ := rankOrder r
  unfold HasWallSpectrum
  let F := fun (n : ℕ) (u : ℝ) ↦ quarkEnergy hT μ a₀ m β t n - wallPotential N μ₀ W u * n
  let l := -(W / N) * Q
  let r' := -(W / N) * (Q + N : ℕ)
  let q := Sum.elim (fun _ : {v // s v = false} ↦ Q) (fun _ : {v // s v = false} ↦ Q + N)
  have hc : 0 ≤ c ∧ c ≤ 1 := by
    have := abs_le.mp h.2.1
    constructor <;> linarith
  obtain ⟨-, -, Ψ, Φ, A, B, i, j, hp, hq', -, -, -, -, hab, hspec⟩ := h
  have hn : Fintype.card ({v // s v = false} ⊕ {v // s v = false}) = L := by
    rw [Fintype.card_sum, ← two_mul, hL]
  have hs := fun u (hu : 0 ≤ u) (hu' : u ≤ 1) ↦ hq.mixed_band hT μ r ha₀
    (NeZero.pos L) hn (Q := q) (μ' := wallPotential N μ₀ W u)
    (mul_nonneg (sub_nonneg.mpr hε.le) hW.le) (Sum.rec hp hq') (hspec u hu hu')
  have he : A i + c * l = B j + (c - 1) * r' := by
    exact sub_eq_zero.mp ((hab c).trans (by ring))
  have hl : ∀ u, F Q u = A i + u * l := by
    have H := ((hs c hc.1 hc.2).2.1 (.inl i)).2
    change min (A i + c * l) (B j + (c - 1) * r') ≤ F Q c ∧ F Q c ≤ A i + c * l at H
    rw [← he, min_self] at H
    intro u
    simpa [F, l] using wall_line (t := 0) (a := quarkEnergy hT μ a₀ m β t Q)
      (N := N) (Q := Q) (μ₀ := μ₀) (c := c) (W := W) (b := A i)
      (by rw [sub_zero]; exact le_antisymm H.2 H.1) u
  have hr : ∀ u, F (Q + N) u = B j + (u - 1) * r' := by
    have H := ((hs c hc.1 hc.2).2.1 (.inr j)).2
    change min (A i + c * l) (B j + (c - 1) * r') ≤ F (Q + N) c ∧
        F (Q + N) c ≤ B j + (c - 1) * r' at H
    rw [he, min_self] at H
    intro u
    exact wall_line (t := 1) (b := B j) (N := N) (Q := Q + N) (c := c) (W := W)
      (μ₀ := μ₀) (a := quarkEnergy hT μ a₀ m β t (Q + N)) (le_antisymm H.2 H.1) u
  intro _
  refine ⟨((hs c hc.1 hc.2).2.1 (.inl i)).1, ((hs c hc.1 hc.2).2.1 (.inr j)).1, ?_⟩
  intro u hu hu' _ _
  have H := hs u hu hu'
  have hg : min (A i + u * l) (B j + (u - 1) * r') = min (F Q u) (F (Q + N) u) := by
    rw [hl, hr]
  refine ⟨?_, ?_, fun n hne hne' hn ↦ ?_⟩
  · change F Q u - F (Q + N) u = _
    rw [hl, hr]
    exact hab u
  · have hb := H.1
    rw [hg] at hb
    exact hb
  · have hb := H.2.2 n (Sum.rec (fun _ ↦ hne) (fun _ ↦ hne')) hn
    rw [hg] at hb
    exact hb

/-- **The crossing of the two half-baryon bands on a ring.** For one interval of
hoppings independent of length, the ground sector changes exactly once in the
window `W/2 ≤ N (μ - quarkOnset) ≤ 3W/2`. For `ε < 1/32` the central quarter
contains the crossing and has an isolated band of `L` levels. -/
theorem exists_wall_crossing_spectrum [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 32) :
    ∃ x : ℝ, 0 < x ∧ ∀ {a₀ M τ W : ℝ}, 0 < a₀ → 0 < M → 0 < τ →
      τ ≤ x * min (a₀ * fundamentalCasimir (Fin N)) M →
      W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
      τ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x * W →
      ∀ {L : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin 1 → ZMod L)], 4 < L → L % 4 = 2 →
        8 * L * Real.exp (-(L / 4)) ≤ ε * (1 / 2) →
      ∀ {m : (Fin 1 → ZMod L) → ℝ}
        (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ},
      IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      0 < W ∧ ∃ (Q : ℕ) (c : ℝ), 4 * Q + 2 * N = 3 * N * L ∧ |c - 1 / 2| ≤ ε ∧
        HasWallSpectrum hT μ a₀ m β t Q (quarkOnset hN hT μ a₀ M τ) W ε c := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨_, _, _, _, x, hq, hx, H⟩ :=
    exists_resolved_wall hT μ hN hε (by linarith) (η := 1 / 2) (by norm_num) le_rfl
  refine ⟨x, hx, ?_⟩
  intro a₀ M τ W ha₀ hM hτ ht hW hs L _ _ i hL ho hsize m β t hm ht' htr
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin 1 → ZMod L) _ Fintype.decidablePiFintype i
  let _ := rankOrder r
  obtain ⟨hpos, s, -, hc, -, Q, c, hp⟩ :=
    H ha₀ hM hτ ht hW hs hL ho hsize r β hm ht' htr
  exact ⟨hpos, Q, c, hp.1, hp.2.1, hp.spectrum hT μ hq r ha₀ (by omega) hpos (by linarith)⟩

end LGT.YangMills
