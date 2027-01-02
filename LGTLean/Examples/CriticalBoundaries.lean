/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CriticalLevels
import LGTLean.Examples.CriticalPhaseMeans
import LGTLean.Net.PhaseIntegration

/-!
# The traces at the transition from their values at two other couplings

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on a square torus of side `2 ℓ`, with the projections `P_e`
on zero electric flux and `Q_p` on trivial holonomy. The dual description is a Potts model with
spins in the dual group; its trace with a spatial twist `γ` and a twist `k` in time is
`twistedTrace (2 ℓ) γ k a b`, and `spinTrace` is the trace without twists. In discrete time with
`r` steps per unit, the Potts model is a sum over random sets `O` of open bonds of the space-time
torus (`SpaceTime.prob`).

Let `M = 2 ℓ`. `twistedTrace M γ k a b` is the trace of `exp (M H_γ)` times the shift by `k`, so
that the extent in time is the side of the torus. Consider a path of couplings `(a e^t, b)`,
`l ≤ t ≤ r`, with `l < 0 < r` and `0 < a e^t < b`, which crosses the transition at `t = 0`, and a
nontrivial twist. Write `T(t)` for the twisted trace and `W(t)` for the untwisted one minus `T(t)`.
Let `p(t)` be the limit of the logarithm of the untwisted trace divided by `M³`, and suppose that

* `e^{-M³ p(l)} T(l) = 1` and `e^{-M³ p(r)} W(r) = q` up to `ε`;
* away from `t = 0` the density of open spatial bonds on large tori agrees with that in boxes of a
  fixed radius, with a free boundary for `t < 0` and a wired one for `t > 0`, up to `η`
  (`StableBoxes`).

Then `e^{-M³ p(0)} T(0) = 1` and `e^{-M³ p(0)} W(0) = q`, up to an error linear in `ε` and `M³ η`.
The idea: on the whole path the logarithmic derivative of `T` in `t` agrees with the box density
with a free boundary up to small errors, and for `t < 0` so do the difference quotients of `M³ p`;
similarly for `W` with a wired boundary. The hypotheses are not proved in this file; see
`LGTLean/Examples/CriticalEndpoints.lean`.

## Main definitions

* `LGT.AbelianPotts.BoundaryData`: the hypotheses. `LGT.AbelianPotts.comparisonRadius`: the
  radius.

## Main results

* `LGT.AbelianPotts.twoTraces_of_boundaries`,
  `LGT.AbelianPotts.eventually_twoTraces_of_boundaries`.
-/

open Filter Topology Set

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
  {ℓ : ℕ} [NeZero ℓ] {a b l r η ε : ℝ} {γ : Fin 2 → Dual G} {k : Dual G}

private theorem rates_mono {K : Type*} [CommGroup K] [Fintype K] {M m R : ℕ}
    [NeZero M] [NeZero m] (ha : 0 < a) (hb : 0 < b) (h : PhaseRates K M m
      (Fintype.card K) a b R ε) (hle : ε ≤ η) :
    PhaseRates K M m (Fintype.card K) a b R η := by
  intro γ k hγ P A Z D W
  have hz : 0 < Z := Finset.sum_pos (fun _ _ ↦ HomogeneousClusters.clusterWeight_pos
    (odds_pos (by positivity) ha hb (Nat.cast_pos.mpr (NeZero.pos _))) ∅ _)
      Finset.univ_nonempty
  have hg := mul_le_mul_of_nonneg_right hle hz.le
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h γ k hγ
  exact ⟨⟨h₁.trans (add_le_add_right hg _), h₂.trans (add_le_add_right hg _)⟩,
    h₃.trans (add_le_add_right hg _), h₄.trans (add_le_add_right hg _)⟩

/-- The radius `⌊M / 32⌋ + 4 (⌊M / 64⌋ + 1) + 4` of the boxes used on the torus of side `M`. -/
def comparisonRadius (L : ℕ) := L / 32 + (4 * (L / 64 + 1) + 4)

/-- The hypotheses at the two ends of the path `(a e^t, b)`, `l ≤ t ≤ r`, for one twist `(γ, k)` on
the torus of side `M`, with the limiting pressure `p`, the local error `η` and the error `ε` at the
ends. -/
structure BoundaryData (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (M : ℕ) [NeZero M] (γ : Fin 2 → Dual G) (k : Dual G)
    (a b l r η ε : ℝ) (p : ℝ → ℝ) : Prop where
  /-- The limiting pressure is continuous at the transition `t = 0`. -/
  continuous : ContinuousAt p 0
  /-- The pressure on the tori of side `2 (n + 1)` converges to `p t`. -/
  pressure : ∀ t ∈ Icc l r, Tendsto (fun n : ℕ ↦
    cellPressure (Dual G) (2 * (n + 1)) (a * Real.exp t) b) atTop (𝓝 (p t))
  /-- The density of open spatial bonds agrees with that in boxes of radius `comparisonRadius M`,
  with a free boundary for `t < 0` and a wired one for `t > 0`, up to `η`. -/
  localMeans : StableBoxes (Dual G) a b l r (comparisonRadius M) η
  /-- At `t = l` the twisted trace times `e^{-M³ p(l)}` is within `ε` of `1`. -/
  left : |bulkPhase M γ k true a b p l - 1| ≤ ε
  /-- At `t = r` the untwisted trace minus the twisted one, times `e^{-M³ p(r)}`, is within `ε` of
  `q`. -/
  right : |bulkPhase M γ k false a b p r - (Fintype.card G : ℝ)| ≤ ε

/-- **The traces at the transition from two boundary values.** Let the twist be nontrivial, `0 < a`,
`l < 0 < r`, `ℓ ≥ 128`, and let `BoundaryData` hold on the torus of side `M = 2 ℓ` with errors `η`
and `ε < 1`. Suppose that `a e^t < b` and the local estimates `PhaseMeansAt` hold on the path, that
`η` is at least `(1 + 6 b (1 + 6 b)) e^{-M / 128}`, and that `2 M³ η (r - l) ≤ 1/2`. Then
`TwoTraces` holds at `a`, `b` with the factor `e^{-M³ p(0)}` and the error
`2 ε + 8 M³ η (q + 1) (r - l)`. -/
theorem twoTraces_of_boundaries {p : ℝ → ℝ}
    (h : γ ≠ 1 ∨ k ≠ 1) (ha : 0 < a) (hl : l < 0) (hr : 0 < r)
    (hsize : 128 ≤ ℓ)
    (hm : ∀ t ∈ Icc l r, a * Real.exp t < b ∧ PhaseMeansAt G ℓ (a * Real.exp t) b)
    (hη : (1 + 6 * b * (1 + 6 * b)) * Real.exp (-((2 * ℓ : ℕ) : ℝ) / 128) ≤ η)
    (hsmall : 2 * (((2 * ℓ : ℕ) : ℝ) ^ 3 * η) * (r - l) ≤ 1 / 2)
    (hε : ε < 1) (H : BoundaryData G (2 * ℓ) γ k a b l r η ε p) :
    TwoTraces G (2 * ℓ) a b (Real.exp (-(((2 * ℓ : ℕ) : ℝ) ^ 3) * p 0))
      (2 * ε + 2 * (((2 * ℓ : ℕ) : ℝ) ^ 3 * η) * (4 * (Fintype.card G + (1 : ℝ))) *
        (r - l)) := by
  have hb : 0 < b := lt_trans (by positivity) (hm 0 ⟨hl.le, hr.le⟩).1
  have he : 0 ≤ η := le_trans (by positivity) hη
  let L := 2 * ℓ
  let R := comparisonRadius L
  have hL : 2 * (R + 1) < L := by unfold R comparisonRadius L; omega
  have hm' : ∀ t ∈ Icc l r, ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      PhaseRates (Dual G) L m (Fintype.card (Dual G)) (a * Real.exp t) b R (L ^ 3 * η) := by
    intro t ht
    obtain ⟨hab, h₁⟩ := hm t ht
    have ha' : 0 < a * Real.exp t := by positivity
    filter_upwards [h₁ ℓ le_rfl (by omega) b hab le_rfl] with m hh inst
    have hx := hh.2
    rw [← card_dual (G := G)] at hx
    refine rates_mono ha' hb hx (mul_le_mul_of_nonneg_left (le_trans ?_ hη) (by positivity))
    gcongr
  have hD := (abs_le.mp H.left).2
  have hA := (abs_le.mp H.right).2
  have h₀ := bulkPhase_at_corner ha hb hl hr hL (by unfold R comparisonRadius L; omega)
    h he hsmall hm' H.localMeans H.continuous H.pressure (by linarith only [hD, hε])
    (by rw [card_dual]; linarith only [hA, hε])
  rw [card_dual] at h₀
  let C := 2 * ((L : ℝ) ^ 3 * η) * (4 * (Fintype.card G + (1 : ℝ)))
  have hC : 0 ≤ C := by unfold C; positivity
  have hd : |bulkPhase L γ k true a b p 0 - 1| ≤ C * (0 - l) + ε :=
    (abs_sub_le _ _ _).trans (add_le_add h₀.1 H.left)
  have hw : |bulkPhase L γ k false a b p 0 - (Fintype.card G : ℝ)| ≤ C * (r - 0) + ε :=
    (abs_sub_le _ _ _).trans (add_le_add h₀.2 H.right)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans H.left
  have hsum := abs_add_le (bulkPhase L γ k true a b p 0 - 1)
    (bulkPhase L γ k false a b p 0 - (Fintype.card G : ℝ))
  have hs := hsum.trans (add_le_add hd hw)
  simp only [bulkPhase, phaseTrace, Bool.false_eq_true, ite_false, ite_true, Real.exp_zero, mul_one,
    twistedTrace_one] at hd hs
  change TwoTraces G L a b _ (2 * ε + C * (r - l))
  refine ⟨?_, γ, k, h, hd.trans ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hs).1, (abs_le.mp hs).2]
  · linarith only [hε0, mul_nonneg hC hr.le]

/-- Let `x ≥ 1`, let the order `q` of the group satisfy `IsLargeOrderFor q x`, and let `0 < a`,
`l < 0 < r`, `4 log q ≤ a e^l`, `a e^r ≤ 4 x log q` and `a e^r < b`. Then the local estimates hold
on all large tori. So on the torus of side `M = 2 j`, `j` large, for every nontrivial twist, every
`ε < 1` and every `η ≥ (1 + 6 b (1 + 6 b)) e^{-M / 128}` with `2 M³ η (r - l) ≤ 1/2`, the condition
`BoundaryData` implies `TwoTraces` at `a`, `b` with the factor `e^{-M³ p(0)}` and the error
`2 ε + 8 M³ η (q + 1) (r - l)`. -/
theorem eventually_twoTraces_of_boundaries {x : ℝ} (hx : 1 ≤ x)
    (hG : IsLargeOrderFor (Fintype.card G) x)
    (ha : 0 < a) (hl : l < 0) (hr : 0 < r)
    (h₁ : 4 * Real.log (Fintype.card G) ≤ a * Real.exp l)
    (h₂ : a * Real.exp r ≤ x * (4 * Real.log (Fintype.card G)))
    (h₃ : a * Real.exp r < b) :
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
      ∀ η ε : ℝ, (1 + 6 * b * (1 + 6 * b)) * Real.exp (-((2 * j : ℕ) : ℝ) / 128) ≤ η →
      2 * (((2 * j : ℕ) : ℝ) ^ 3 * η) * (r - l) ≤ 1 / 2 →
      ε < 1 → ∀ p : ℝ → ℝ, BoundaryData G (2 * j) γ k a b l r η ε p →
      TwoTraces G (2 * j) a b (Real.exp (-(((2 * j : ℕ) : ℝ) ^ 3) * p 0))
        (2 * ε + 2 * (((2 * j : ℕ) : ℝ) ^ 3 * η) * (4 * (Fintype.card G + (1 : ℝ))) *
          (r - l)) := by
  have hb : 0 < b := lt_trans (by positivity) h₃
  filter_upwards [phaseMeans_on (G := G) hx hG hb, eventually_ge_atTop 128] with
    j h hj inst γ k hγ η ε hη hsmall hε p H
  refine twoTraces_of_boundaries hγ ha hl hr hj (fun t ht ↦ ?_) hη hsmall hε H
  have ht' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) ha.le
  exact ⟨ht'.trans_lt h₃, h _ ⟨h₁.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ht.1) ha.le), ht'.trans h₂⟩⟩

end LGT.AbelianPotts

end
